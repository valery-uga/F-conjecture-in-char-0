import PoleIncidence

/-!
# The two different colors on a ray through the last vertex

Confinement and oddness force that vertex to be the only occurrence
of its color in the placement. Its partner of the first color lies on
a Hesse line whose third vertex has color zero.
-/
open scoped Classical
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.BranchGeometry
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

private theorem names : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
    HesseNames a b c := by
  intro a b c h
  have q : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide +kernel
  obtain ⟨v,w,x,y,z,t⟩ := q a b c h
  exact ⟨v,w,x,y,z,t⟩

theorem partner {χ : Hesse → Fin 4} (rule : HesseLineRule χ) (odd : Blocks.parity χ)
    {x y z : Hesse} (tri : ({χ x,χ y,χ z} : Finset (Fin 4)) = {1,2,3})
    (only : ∀ i, general z y i → χ i ≠ χ z) :
    ∃ j l, general j y z ∧ z ≠ l ∧ ¬general z j l ∧ χ j = χ x ∧ χ l = 0 ∧ χ x ≠ 0 := by
  have a := names _ _ _ tri
  have one : (part χ (χ z)).card = 1 := by
    by_contra h
    obtain ⟨i,g,v⟩ := hesse_off_line odd a.nd a.cd.symm h (i:=z) (j:=y) rfl rfl
    exact only i g v
  obtain ⟨j,jx,l,zl,_,line,zero⟩ := hesse_has_partner rule odd a.nd a.nb a.bd.symm one (i:=z) rfl
  exact ⟨j,l,a.general rule jx (j:=y) rfl (l:=z) rfl,zl,line,jx,zero,a.nb⟩

structure Partners (V : Hesse → Pt Ground) (χ : RatFunc Ground → Fin 4)
    (t : TripleIndex) (j l : Hesse) : Prop where
  good : Good (V j) (V t.val.2.1) (V t.val.2.2)
  ne : (V l).1 ≠ (V t.val.2.2).1
  onRay : runs (sec (V t.val.2.2)) (sec (V j)-sec (V t.val.2.2)) (sec (V l))
  colors : χ (sec (V j)) ≠ χ (sec (V l))

theorem partners (Q : Scales) {T : Table Ground} (core : Core T) {i : T.Active}
    (pos : 0 < T.wt i) {p : Q.Draw} {t : TripleIndex} {n : ℕ}
    (odd : Q.odd T p i) (tri : triangle Q T p t i) (side : Q.confined T n p t i) :
    ∃ j l, Partners (vertices Q p) (T.colors i) t j l := by
  obtain ⟨v⟩ := Q.inhabited
  have hm := liftMatrix_retained Q.same Q.red (m := fun u => (p u).val) (p v).property
  have rule := core.law.draw_line_rule_ops T.wt_nn Q.root_cube Q.root_ne hm Q.room7
    Q.root_mem (liftMatrix_small Q.global_small (fun u => (p u).val)) i pos
  let χ := fun j => T.colors i (label Q p j)
  have eq : T.colors i ∘ drawLabels (Q.G.emb zetaO)
      (Q.G.emb.mapMatrix (liftMatrix Q.G (fun u => (p u).val))) = χ := by
    funext j
    rw [Function.comp_apply,drawLabels_sec]
    rfl
  rw [eq] at rule
  have parity : Blocks.parity χ := by rw [←eq]; exact odd
  have only (j) (g : general t.val.2.2 t.val.2.1 j) : χ j ≠ χ t.val.2.2 := by
    intro e
    have good := (draw_good (Nine.quadratic Q.root_cube Q.root_ne) hm g).swap_ends
    have small := (Finset.mem_filter.mp (member Q n p j)).1
    exact not_on good (side _ small ⟨_,_,rfl⟩ (.inr e))
  unfold BranchGeometry.triangle at tri
  rw [seen_three] at tri
  obtain ⟨j,l,gj,zl,line,color,zero,nz⟩ := partner rule parity
    (x:=t.val.1) (y:=t.val.2.1) (z:=t.val.2.2) tri only
  have good := draw_good (Nine.quadratic Q.root_cube Q.root_ne) hm gj
  exact ⟨j,l,good,(draw_injective hm).ne zl.symm,
    along_line Q.root_cube Q.root_ne hm gj.2.1.symm line,
    fun e => nz (color.symm.trans (e.trans zero))⟩

#print axioms partners
end ConcreteF.ManyPole

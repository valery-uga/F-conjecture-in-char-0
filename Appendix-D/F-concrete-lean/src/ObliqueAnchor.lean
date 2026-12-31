import ObliqueRows

/-!
# Two inactive Hesse partners on a confined placement

Both confined colors are singletons on the placement. The Hesse
partner on the line between them is inactive. An inactive partner
on another line lies off the first line.
-/
open scoped Classical
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Localization RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.BranchGeometry
open ConcreteF.ManyPole (not_on along_line)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1350000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

theorem singleton {χ : Hesse → Fin 4} {z y : Hesse} (odd : Blocks.parity χ)
    (nz : χ z ≠ 0) (diff : χ z ≠ χ y)
    (only : ∀ i, general z y i → χ i ≠ χ z) : (part χ (χ z)).card = 1 := by
  by_contra h
  obtain ⟨i,g,v⟩ := hesse_off_line odd nz diff h (i:=z) (j:=y) rfl rfl
  exact only i g v

theorem zero_on {χ : Hesse → Fin 4} {y z : Hesse} (rule : HesseLineRule χ)
    (odd : Blocks.parity χ) (ny : χ y ≠ 0) (nz : χ z ≠ 0) (diff : χ z ≠ χ y)
    (only : ∀ i, general z y i → χ i ≠ χ z)
    (also : ∀ i, general y z i → χ i ≠ χ y) :
    ∃ a, ¬general y z a ∧ χ a = 0 := by
  have one := singleton odd nz diff only
  have two := singleton odd ny diff.symm also
  obtain ⟨j,cj,t⟩ := hesse_has_partner rule odd nz ny diff one (i:=z) rfl
  have eq : j = y := Finset.card_le_one.mp two.le j (part_at.mpr cj) y (part_at.mpr rfl)
  subst j
  obtain ⟨a,_,_,g,h⟩ := t.swap (fun e => diff (congrArg χ e))
  exact ⟨a,g,h⟩

abbrev Index := Paint × Hesse × Hesse

def anchor (V : Hesse → Pt Ground) (t : TripleIndex) (χ : RatFunc Ground → Fin 4) (s : Index) :=
  let y := sec (V t.val.2.1)
  let z := sec (V t.val.2.2)
  runs y (z-y) (sec (V s.2.1)) ∧ ¬runs y (z-y) (sec (V s.2.2)) ∧
  s.1.val (χ y) = 1 ∧ s.1.val (χ z) = 2 ∧ s.1.val (χ (sec (V t.val.1))) = 3 ∧
  χ (sec (V s.2.1)) = 0 ∧ χ (sec (V s.2.2)) = 0

theorem anchors (Q : Scales) {T : Table Ground} (core : Core T) {i : T.Active}
    (pos : 0 < T.wt i) {p : Q.Draw} {t : TripleIndex} {n : ℕ}
    (odd : Q.odd T p i) (tri : triangle Q T p t i) (side : Q.confined T n p t i) :
    ∃ s, anchor (vertices Q p) t (T.colors i) s := by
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
    exact not_on good (side _ (Finset.mem_filter.mp (member Q n p j)).1 ⟨_,_,rfl⟩ (.inr e))
  have also (j) (g : general t.val.2.1 t.val.2.2 j) : χ j ≠ χ t.val.2.1 := by
    intro e
    have good := (draw_good (Nine.quadratic Q.root_cube Q.root_ne) hm g).swap_ends.swap_right
    exact not_on good (side _ (Finset.mem_filter.mp (member Q n p j)).1 ⟨_,_,rfl⟩ (.inl e))
  unfold BranchGeometry.triangle at tri
  rw [seen_three] at tri
  obtain ⟨ny,nz,ne,tr⟩ := (by decide +kernel : ∀ a b c : Fin 4,
    ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
    b ≠ 0 ∧ c ≠ 0 ∧ c ≠ b ∧ TriEnergy.tricolor b c a) _ _ _ tri
  obtain ⟨a,gen,za⟩ := zero_on rule parity ny nz ne only also
  obtain ⟨j,l,gj,zl,line,_,zero,_⟩ := ManyPole.partner rule parity
    (x:=t.val.1) (y:=t.val.2.1) (z:=t.val.2.2) tri only
  have good := draw_good (Nine.quadratic Q.root_cube Q.root_ne) hm gj
  obtain ⟨f,b,c,d⟩ := Row.star_repaint _ _ _ tr
  refine ⟨(f,a,l),along_line Q.root_cube Q.root_ne hm t.property.2.2.1 gen,?_,b,c,d,za,zero⟩
  intro onOld
  have ray := along_line Q.root_cube Q.root_ne hm gj.2.1.symm line
  have sl := sec_ne ((draw_injective hm).ne zl)
  exact not_on good ((same_run (last_runs _ _) onOld sl _).mpr
    ((same_run (base_runs _ _) ray sl _).mp (last_runs _ _)))

#print axioms anchors
end ConcreteF.Oblique

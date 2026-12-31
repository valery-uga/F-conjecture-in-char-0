import GroupConflict
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
variable {T : Table Ground} {p r k t d : ℕ} {V : Type} [Fintype V]
  {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

theorem ColorInput.refine_place (a : ColorInput T p r k π A) (core : Core T)
    (rt : r ≤ t) (fit : E (E t) ≤ jump k r)
    {η : ℝ} (b : Affine T p (fine p) t d η) (dd : E (E t) ≤ d)
    (nn : 0 ≤ η) (fee : η ≤ initialRate p) :
    ∑ v, mass T.wt (fun u => A v u ∧ ¬ Colors.sees T (fine p) b.f (π v) u) ≤ loss (fine p) + loss (fine p) := by
  have big := a.big.trans (((jump 1000).grows _).trans a.low)
  have top := ((E.grows t).trans (E.grows _)).trans (fit.trans a.paid)
  have test : placed T 1 t (E (E t)) t (initialRate p) b.f :=
    Positive.Family.relax T (raise_bound b.const nn fee)
      (inv_nonneg.mpr (Nat.cast_nonneg _)) le_rfl
      (fun _ => Signed.add_mono _ _ dd (primeP_prime.pos.trans_le (big.trans rt)) le_rfl)
  have c := fresh_conflict core a.big (a.low.trans rt) top
    (a.family.lift rt (primeP_prime.pos.trans_le big) rt fit) test
  have lvl : highLevel (fine p) ≤ highLevel p :=
    WordEst.inv_mono (p100 (a.big.trans ((jump 200).grows _))) ((jump 200).mono ((jump 20).grows _))
  let S := fun v u => A v u ∧ ¬ Colors.sees T (fine p) b.f (π v) u
  have dis : ∀ u v w, S v u → S w u → v = w :=
    fun u v w h l => a.disjoint u v w h.1 l.1
  have total := mass_or T.wt_nn b.cover c
  refine le_trans ?_ total
  suffices ∀ Q : T.Active → Prop, (∀ u v, S v u → Q u) →
      ∑ v, mass T.wt (S v) ≤ mass T.wt Q by
    apply this
    intro u v h
    have reg := a.regular v u h.1
    by_cases ex : ∃ l, highLevel (fine p) ≤ atCore T (b.f l) u
    · obtain ⟨l,hl⟩ := ex
      obtain ⟨m,eq,hm⟩ := a.high v u h.1
      refine Or.inr ⟨reg,siteMap rt m,l,?_,?_,hl⟩
      · exact fun e => h.2 ⟨l,by rw [← e]; exact eq,hl⟩
      rw [Positive.pad_in]
      exact lvl.trans hm
    exact Or.inl ⟨reg,ex⟩
  intro Q inc
  simpa only [flag_true True.intro,mul_one] using
    PoleData.move_disjoint T.wt T.wt T.wt_nn S dis Q (fun _ => True)
      (fun _ => ⟨id,Function.injective_id,fun _ => le_rfl,fun u v _ h => inc u v h⟩)

#print axioms ColorInput.refine_place
end ConcreteF.Windows

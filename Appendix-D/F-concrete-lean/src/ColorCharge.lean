import ColorCombine
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
open Residual.FixedField (sites_fin sites_card)
variable {T : Table Ground} {p q r i j k t : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

theorem error_nn (a : ActiveControl T p r i j π A) (pr : p ≤ r) (v : V) :
    0 ≤ a.error v := by
  refine (mass_nn T.wt_nn _).trans (a.move v id ?_ ?_)
  · exact fun z hz => ((mem_points _).mp hz).mono
      (pr.trans (a.low.trans ((jump j).grows _)))
  intro z _
  simp [closePt,(width_pos (π v) (a.d v)).le]

def fee (A : V → T.Active → Prop) (q : ℕ) (v : V) :=
  if ∃ u, A v u then loss q else 0

theorem fee_sum (a : ColorInput T p r k π A) (large : P (E r) ≤ q) :
    ∑ v, fee A q v ≤ loss p := by
  let S := Finset.univ.filter (fun v => ∃ u, A v u)
  have pr := ((jump 1000).grows _).trans a.low
  have big := a.big.trans pr
  have sub : S.image (fun v => Sum.inr (π v)) ⊆ sites r := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u,h⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨l,eq,_⟩ := a.high v u h
    rw [← eq]
    exact l.property
  have card := (Finset.card_le_card sub).trans (sites_card big)
  rw [Finset.card_image_of_injective _ (fun _ _ e => a.inj (Sum.inr.inj e))] at card
  have fit : S.card*p ≤ q := by
    refine (Nat.mul_le_mul card (pr.trans (E.grows _))).trans ?_
    rw [← pow_two]
    exact (Row.Sc.pow_le_P (p100 (big.trans (E.grows _))) (by decide : 2 ≤ 125)).trans large
  have hp := primeP_prime.pos.trans_le a.big
  have hq := hp.trans_le (pr.trans ((E.grows _).trans ((P.grows _).trans large)))
  unfold fee loss
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [one_mul]; exact_mod_cast fit)

theorem rejected_sum (a : ColorInput T p r k π A) (core : Core T) (rt : r ≤ t)
    (fit : E (E t) ≤ jump k r) {η : ℝ} (b : Affine T p p t q η) (dd : E (E t) ≤ q)
    (nn : 0 ≤ η) (price : η ≤ initialRate p) :
    ∑ v, mass T.wt (rejected T (A v) p b.f (π v)) ≤ loss p + (loss p + loss p) := by
  let U := fun v u => A v u ∧ u.1.val ∉ T.safeOut omegaK actionDepth
  have dis : ∀ u v w, U v u → U w u → v = w :=
    fun u v w h l => a.disjoint u v w h.1 l.1
  have uns := boundary core a.big (a.low.trans (((jump k).grows _).trans a.paid))
  have uq : ∑ v, mass T.wt (U v) ≤ loss p := by
    refine le_trans ?_ uns
    simpa only [flag_true True.intro,mul_one] using
      PoleData.move_disjoint T.wt T.wt T.wt_nn U dis
        (fun u => Cert (plane p) (T.colors u) ∧ u.1.val ∉ T.safeOut omegaK actionDepth)
        (fun _ => True) (fun _ => ⟨id,Function.injective_id,fun _ => le_rfl,
          fun u v _ h => ⟨a.regular v u h.1,h.2⟩⟩)
  have e := add_le_add uq (a.refresh core rt fit b dd nn price)
  rw [← Finset.sum_add_distrib] at e
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) e
  refine (mass_mono T.wt_nn ?_).trans (mass_union_le T.wt_nn _ _)
  rintro u ⟨hu,no⟩
  exact (Classical.em (u.1.val ∈ T.safeOut omegaK actionDepth)).elim
    (fun h => Or.inr ⟨hu,fun g => no ⟨h,g⟩⟩) (fun h => Or.inl ⟨hu,h⟩)

#print axioms fee_sum
#print axioms rejected_sum
end ConcreteF.Windows.Colors

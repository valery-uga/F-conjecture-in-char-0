import TagRefresh

/-! Obtain new horizontal families with smaller drift, retaining the original threshold. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono sites_arch sites_fin)
open ConcreteF.TriEnergy.Signed (moveConst atCore)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x t j : ℕ}

structure Fresh (T : Table Ground) (x t j : ℕ) where
  r : ℕ
  low : t ≤ r
  cap : jump j r ≤ jump (j+8) t
  f : ↥(sites r) → T.Point → ℝ
  family : placed T 1 r (jump j r) r (LinearChild.loss t) f
  bound : ∀ v p, f v p ≤ 1
  cover : mass T.wt (fun i => childAt T x i ∧ ¬∃ v, jointLevel x ≤ atCore T (f v) i) ≤ 4*loss

theorem new_family (core : Core T) (hx : Outer x) (le : x ≤ t)
    (cap : jump (j+8) t ≤ actionDepth) : Nonempty (Fresh T x t j) := by
  obtain ⟨a,early,same⟩ := Regular.paired_ordered j core hx.large le_rfl le
    (loss_small hx) (by norm_num [loss]) le_rfl cap
  let r := a.w 0
  have sr : a.s ≤ r := (E.grows _).trans (a.earlier 0)
  let f := halfPair (a.y 0) (a.y 1)
  have eq : Row.motion (1 : RatFunc Ground) = moveConst := by
    funext z
    simp [Row.motion,moveConst]
  have pre : placed T 1 a.s (jump j r) r (LinearChild.loss t) f := by
    unfold placed
    rw [eq]
    refine half_family (a.family 0) (a.family 1) ?_ ?_
    · exact fun _ => Finset.subset_union_left
    intro v
    unfold Regular.tests
    rw [same 1]
    exact Finset.subset_union_left
  let e := siteMap sr
  have rp := primeP_prime.pos.trans_le (a.big.trans sr)
  refine ⟨⟨r,early.trans sr,a.cost 0,Positive.pad e f,
    pre.lift sr rp le_rfl le_rfl,?_,?_⟩⟩
  · intro v p
    by_cases h : ∃ l, e l = v
    · obtain ⟨l,rfl⟩ := h
      rw [pad_in]
      change (1/2:ℝ)*(a.y 0 l p + a.y 1 l p) ≤ 1
      linarith only [a.value 0 l p,a.value 1 l p]
    rw [pad_out _ _ h]
    exact zero_le_one
  refine (mass_mono T.wt_nn ?_).trans a.cover
  rintro i ⟨on,none⟩
  refine ⟨on,?_⟩
  rintro ⟨l,v,seen⟩
  apply none
  refine ⟨e v,?_⟩
  rw [pad_in]
  change Regular.level x loss / 2 ≤ (1/2:ℝ)*(atCore T (a.y 0 v) i + atCore T (a.y 1 v) i)
  change Regular.level x loss ≤ _ at seen
  have v0 : 0 ≤ atCore T (a.y 0 v) i := (a.family 0).pos v _
  have v1 : 0 ≤ atCore T (a.y 1 v) i := (a.family 1).pos v _
  fin_cases l <;> simp only [Fin.zero_eta,Fin.mk_one] at seen <;> linarith only [v0,v1,seen]

#print axioms new_family
end ConcreteF.Windows.Initial

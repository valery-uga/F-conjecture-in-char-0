import ResidualHierarchy

/-!
# One finite request at the selected chart

For the fixed-depth form, the caller asks for translations at the
whole selected place set. The output motion tests then involve a
single place each. The intermediate stage and its arithmetic costs
are eliminated from this statement. The estimate is uniform over
all permitted regular certificates and input functions.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
set_option maxHeartbeats 1700000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {K : Size} {x d : ℕ} {α τ δ η : ℝ}
    {F : T.Active → Prop} {f g : T.Point → ℝ} {B : Finset (RatFunc Ground)}

theorem restrict_motion {S : Type} [Fintype S] {y : S → T.Point → ℝ}
    {R U : S → Finset (Posn Ground)} {l : ℝ}
    (h : Signed.Result T F f g y R τ l δ η) (sub : ∀ i, U i ⊆ R i) :
    Signed.Result T F f g y U τ l δ η := by
  obtain ⟨r,hr,motion⟩ := h.motion
  exact ⟨h.finite,h.pos,h.size,⟨r,hr,fun i _ h => motion i _ (sub i h)⟩,h.cover⟩

theorem end_le_chart (a : RegularFrame T K x α) (lim : H 2 K x ≤ d) (big : primeP ≤ x) :
    H 0 K a.b ≤ d :=
  ((H 0 K).mono a.price).trans ((hierarchy K big).2.trans lim)

def additiveTests (a : RegularFrame T K x α) :=
  placeShifts moveConst (sites a.x) (H 0 K a.b) (cutDenom a.x)

def singleTests (a : RegularFrame T K x α) (d : ℕ) (i : Fin 2) :=
  targets moveConst (pairAction Ground i) (sites a.x) (cutWindow a.x) (K a.b) d

def LocalWitness (a : RegularFrame T K x α) (d : ℕ) (F : T.Active → Prop)
    (g : T.Point → ℝ) (τ δ η : ℝ) :=
  ∀ i, ∃ y : ↥(sites a.x) → T.Point → ℝ,
    Signed.Result T F (a.f i) g y (singleTests a d i) τ (level τ δ) δ η ∧
    ∀ v p, y v p ≤ 1

theorem regular_singletons (a : RegularFrame T K x α) (big : primeP ≤ x)
    (st : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (sd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (sη : (x:ℝ)⁻¹ ≤ η)
    (labels : B ⊆ opSet omegaK x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : H 2 K x ≤ d) (sub : ∀ i, F i → Physical.Cert B (T.colors i))
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (additiveTests a) (2*workError τ δ (starRate x) η)) :
    LocalWitness a d F g τ δ η := by
  let N := roundsAt τ δ (starRate x) η
  let h := fun _ : ℕ => K a.b
  let L := regularLayers a big h τ δ η
  have xb := (E.grows a.x).trans a.window
  have base := a.large.trans xb
  have paid := (E.grows (frameSize x)).trans base
  have hx := (input_big big).trans a.large
  have high := million (hx.trans xb)
  have rate := inv_anti₀ (budget_pos (frame_big big)) (Nat.cast_le.mpr paid)
  have t := rate.trans (reciprocal_frame big)
  have steps : N ≤ a.b^103 := stages_le_pow high (t.trans st) (t.trans sd)
    (rate.trans (star_precision big)) (t.trans sη)
  have cost : Charges K a.b N h := fun i _ =>
    ⟨(hx.trans xb).trans (K.grows _),K.mono (final_big _ _ _)⟩
  have depth : L.atDepth 0 ≤ H 0 K a.b :=
    planned_bound high ((sites_card hx).trans a.window) (cutDenom_pos hx) (sites a.b)
      steps cost
  have win : L.denom 0 = cutDenom a.x := by
    change cutDenom a.x * _ ^ (0:ℕ) = _
    rw [pow_zero,mul_one]
  have drift : Moves T g (L.support moveConst 0) (2*workError τ δ (starRate x) η) := by
    intro z hz
    apply dg z
    obtain ⟨u,hu,near,rfl⟩ := (placeShifts_mem _ _).mp hz
    rw [win] at near
    exact (placeShifts_mem _ _).mpr ⟨u,opSet_mono _ depth hu,
      fun v hv => near v (sites_mono xb hv),rfl⟩
  have bound := end_le_chart a lim big
  have cap := paid.trans (((H 0 K).grows _).trans bound)
  obtain ⟨_,width,result⟩ := regular_places a big st ht1 sd hd1 sη labels linear test
    ex cap sub cost fg ng bg drift
  have last : offerLimit K a.b N ≤ d := by
    have e := (bill high steps K).trans bound
    exact ((E.grows _).trans ((E.grows _).trans ((E.grows _).trans
      ((E.grows _).trans (E.grows _))))).trans e
  intro i
  obtain ⟨j,hj,y,out,pt⟩ := result i
  have endWidth := (width j hj.le).trans
    ((E.mono (stage_incr K a.b hj.le)).trans last)
  refine ⟨y,restrict_motion out ?_,pt⟩
  intro v
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  exact add_mono _ _ le_rfl (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (L.denom_pos _))) endWidth

#print axioms regular_singletons
end ConcreteF.TriEnergy.Residual.FixedField

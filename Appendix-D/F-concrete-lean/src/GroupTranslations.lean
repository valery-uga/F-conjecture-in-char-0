import GroupPolynomial

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
variable {K : ExplicitCurve.Size}
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} [Fintype I] {D : I → AllPlaces Ground}
    {Y : I → Finset (Posn Ground)} {T : Table Ground}
    {f h : I → T.Point → ℝ} {t r j : ℕ} {τ δ η : ℝ}

def polySet (v : AllPlaces Ground) (b : ℕ) (ρ : ℝ) :=
  (box false v b ρ).image translation

def polyLayers (good : ∀ i, ∀ g ∈ Y i, Normalizes (D i) d g) : Layers I Y d where
  sets i := polySet (D i)
  one i b z hz := Finset.mem_image.mpr ⟨_,zero_box hz.le,by ext1 u; simp⟩
  mono _ _ _ _ _ h l := Finset.image_mono translation (box_mono h l)
  mul i b z _ hz a ha x hx := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,box_mono (by omega : b+1 ≤ b+16)
      (by linarith only [hz] : z+z ≤ 100*z) (box_add hw hu),translation_add _ _⟩
  conj i _ _ db _ a ha y hy := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    exact (good i y hy).conjugate db hu

theorem join_poly (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1)
    (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hf : Family T f Y (loss (E t)))
    (hg : Family T h (fun i => polySet (D i) (rise K (j+5) r) (r:ℝ)⁻¹) (loss (E t)))
    (good : ∀ i, ∀ g ∈ Y i, Normalizes (D i) (rise K j (E (E r))) g) :
    ∃ b : I → T.Point → ℝ, Family T b (fun i =>
      polySet (D i) (rise K j (E (E r))) (E (E r):ℝ)⁻¹ ∪ Y i) η ∧
      (∑ i, mass T.wt (clipEvent T (f i) (h i) (b i) τ (clipSize τ δ))) ≤ δ/16 :=
  (polyLayers good).combine big late ht ht1 hd hd1 he hf hg

#print axioms join_poly
end ConcreteF.Windows.Observe

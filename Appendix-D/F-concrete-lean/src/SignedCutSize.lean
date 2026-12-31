import SignedCutSelect
import VecClipRates

/-!
# Arithmetic cost of the signed place comparison

The elementary growth functions bound both the total size of the
Boolean cube and the loss of width at every successive averaging stage.
All places and tolerances have been selected before these lists.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.CRT ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {x a : ℕ} {τ δ η₀ η : ℝ} {S U : Places}

theorem count_terms (J : Type*) [Fintype J] :
    familyLen J = 1 + (Fintype.card J + 2^(Fintype.card J)) := by
  simp only [familyLen, Idx, Fintype.card_sum, Fintype.card_unit, card_cut]

theorem count_small (xp : 2 ≤ x) (hs : S.card ≤ x) : Within x 3 (familyLen ↥S) := by
  rw [count_terms, Fintype.card_coe]
  have h1 := Within.start xp (by omega : 1 ≤ x)
  have h2 := Within.start xp xp
  have s := Within.start xp hs
  exact h1.add (s.add (h2.pow s))

def layersAt (x a : ℕ) (pa : 0 < a) (U S : Places) (r : ℝ) : Layers :=
  ⟨U,a,selectionDepth (E x)+1,pa,familyLen ↥S,stages r⟩

theorem layers_width (hx : 10^6 ≤ x) (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x)
    (U : Places) {r : ℝ} (n : stages r ≤ x^103) :
    let L := layersAt x a ha U S r
    4*(2*L.denom L.steps) ≤ E x := by
  have xp : 2 ≤ x := by omega
  have h1 := Within.start xp (by omega : 1 ≤ x)
  have h2 := Within.start xp xp
  have h4 := Within.start xp (by omega : 4 ≤ x)
  have c := count_small xp hs
  have b := Within.start xp ax
  have step := ((Within.start xp (le_refl x)).pow (Within.start xp
    (by omega : 103 ≤ x))).weaken n
  have wide := h4.mul (h2.mul (b.mul ((h4.mul (c.add h1)).pow step)))
  exact wide.pay (by omega)

theorem layers_price (hx : 10^6 ≤ x) (hs : S.card ≤ x) (ha : 0 < a)
    (U : Places) {r : ℝ} (n : stages r ≤ x^103) :
    (layersAt x a ha U S r).atDepth 0 ≤ E (selectionDepth (E x)) := by
  let y := selectionDepth (E x)
  have grow (v : ℕ) : v ≤ splitDepth v := (E.grows _).trans (E.grows _)
  have xy : x ≤ y := ((E.grows x).trans (grow (E x))).trans (grow _)
  have yp : 2 ≤ y := by omega
  have h1 := Within.start yp (by omega : 1 ≤ y)
  have c := count_small yp (hs.trans xy)
  have step := ((Within.start yp xy).pow (Within.start yp
    (by omega : 103 ≤ y))).weaken n
  have dep := ((Within.start yp (le_refl y)).add h1).add (step.mul (c.add h1))
  simpa only [Layers.atDepth, layersAt, Nat.sub_zero] using dep.pay (by omega)

theorem layers_ready (hx : 10^6 ≤ x) (hp : primeP ≤ x)
    (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x) (sub : S ⊆ U)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ U → Ideal.absNorm v.asIdeal ≤ P x)
    {t : ℝ} (pt : (a:ℝ)⁻¹ ≤ t)
    (ht : (x:ℝ)⁻¹ ≤ τ) (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ η₀)
    (hz : (x:ℝ)⁻¹ ≤ η) :
    let r := workError τ δ η₀ η
    Adequate (layersAt x a ha U S r) S (E x) t r ∧
    Tree.levels (cutError τ δ η₀/2) ≤ E x ∧
    (layersAt x a ha U S r).atDepth 0 ≤ E (selectionDepth (E x)) := by
  have r : 0 < workError τ δ η₀ η := by
    have x0 : 0 < (x:ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (by positivity) (tolerance_lower hx ht hd he hz)
  have n : stages (workError τ δ η₀ η) ≤ x^103 := stages_le_pow hx ht hd he hz
  have xp : 2 ≤ x := by omega
  refine ⟨⟨hp.trans (E.grows _),sub,fun v hv => (cap v hv).trans (P.mono (E.grows _)),
      le_rfl,rfl,stages_bound r,layers_width hx hs ha ax U n,pt⟩,
    (levels_le_pow hx ht hd he).trans ?_,layers_price hx hs ha U n⟩
  exact ((Within.start xp (le_refl x)).pow
    (Within.start xp (by omega : 102 ≤ x))).pay (by omega)

#print axioms count_terms
#print axioms layers_ready
end ConcreteF.TriEnergy.Signed

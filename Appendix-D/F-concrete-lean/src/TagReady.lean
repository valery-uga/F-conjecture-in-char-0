import TagWindows

open scoped Classical BigOperators
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {K : Size} {a x N : ℕ} {h : ℕ → ℕ}
  {S U : Places} {τ δ η₀ η t r : ℝ}

theorem dual_ready (hx : 10^6 ≤ x) (hp : primeP ≤ x)
    (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x) (sub : S ⊆ U)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ U → Ideal.absNorm v.asIdeal ≤ P x)
    (pt : (a:ℝ)⁻¹ ≤ t)
    (ht : (x:ℝ)⁻¹ ≤ τ) (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ η₀)
    (hz : (x:ℝ)⁻¹ ≤ η)
    (count : N = 2*stages (workError τ δ η₀ η))
    (charge : ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K x i)) :
    let L := planned K x a ha U S h N
    Adequate L S (offerLimit K x N) t (workError τ δ η₀ η) ∧
    Tree.levels (cutError τ δ η₀/2) ≤ offerLimit K x N ∧
    L.atDepth 0 ≤ H 0 K x ∧
    (∀ i ≤ N, 4*(2*L.denom (jump h i)) ≤ offerLimit K x i) := by
  have width := width_price (planned K x a ha U S h N) hx hs ax rfl charge
  have wn : N ≤ x^103 := count ▸ Residual.FixedField.two_stages hx ht hd he hz
  have endle := final_big K x N
  have xp : 2 ≤ stageSize K x N := (show 2 ≤ x by omega).trans (stage_ge _ _ _)
  have hundred : 103 ≤ stageSize K x N := (show 103 ≤ x by omega).trans (stage_ge _ _ _)
  have stop : Tree.levels (cutError τ δ η₀/2) ≤ offerLimit K x N :=
    (levels_le_pow hx ht hd he).trans
      (((Within.start xp (stage_ge _ _ _)).pow
        (Within.start xp (show 102 ≤ stageSize K x N by omega))).pay (by omega))
  have pos : 0 < (x:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (ha.trans_le ax))
  have r : 0 < workError τ δ η₀ η := by
    exact lt_of_lt_of_le (by positivity) (tolerance_lower hx ht hd he hz)
  have en : 4 ≤ (N:ℝ) * (workError τ δ η₀ η)^2 := by
    rw [count]
    exact (stages_bound r).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg _))
  exact ⟨⟨hp.trans endle,sub,fun v hv => (cap v hv).trans (P.mono endle),
    le_rfl,rfl,en.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jump_ge h N)) (sq_nonneg _)),
    width N le_rfl,pt⟩,stop,planned_bound hx hs ha U wn charge,width⟩

#print axioms dual_ready
end ConcreteF.TriEnergy.Signed

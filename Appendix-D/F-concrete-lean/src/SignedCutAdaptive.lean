import SignedCutClock

/-!
# Explicit levels for arbitrary finite displacement requests

An adaptive list is an arbitrary sequence h of requested depths with
the stated bound on the continuation cost K. All motions in the lists
are tested together. The only choices in the proof of selection are
the index of the average and the averaging weights.
-/
open scoped Classical BigOperators
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {K : Size} {a x N : ℕ} {h : ℕ → ℕ}
  {S U : Places} {τ δ η₀ η t r : ℝ}

def planned (K : Size) (x a : ℕ) (pa : 0 < a) (U S : Places) (h : ℕ → ℕ) (N : ℕ) :
    Layers := ⟨U,a,selectionDepth (offerLimit K x N)+1,pa,familyLen ↥S,jump h N⟩

theorem final_big (K : Size) (x N : ℕ) : x ≤ offerLimit K x N :=
  (stage_ge _ _ _).trans (E.grows _)

theorem jump_ge (h : ℕ → ℕ) (n : ℕ) : n ≤ jump h n := (jump_strict h).id_le _

theorem planned_bound (hx : 10^6 ≤ x) (hs : S.card ≤ x) (ha : 0 < a)
    (U : Places) (n : N ≤ x^103)
    (charge : ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K x i)) :
    (planned K x a ha U S h N).atDepth 0 ≤ H 0 K x := by
  let y := selectionDepth (offerLimit K x N)
  have grow (v : ℕ) : v ≤ splitDepth v := (E.grows _).trans (E.grows _)
  have oe : offerLimit K x N ≤ y := (grow _).trans (grow _)
  have xy := (final_big _ _ _).trans oe
  have yp : 2 ≤ y := by omega
  have h1 := Within.start yp (by omega : 1 ≤ y)
  have c := count_small yp (hs.trans xy)
  have j : jump h N ≤ y :=
    ((jump_bound hx charge N le_rfl).trans (E.grows _)).trans oe
  have step := Within.start yp j
  have dep := ((Within.start yp (le_refl y)).add h1).add (step.mul (c.add h1))
  refine le_trans ?_ (bill hx n K)
  simpa only [Layers.atDepth, planned, Nat.sub_zero, y] using dep.pay (by omega)

theorem planned_ready (hx : 10^6 ≤ x) (hp : primeP ≤ x)
    (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x) (sub : S ⊆ U)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ U → Ideal.absNorm v.asIdeal ≤ P x)
    (pt : (a:ℝ)⁻¹ ≤ t)
    (ht : (x:ℝ)⁻¹ ≤ τ) (hd : (x:ℝ)⁻¹ ≤ δ) (he : (x:ℝ)⁻¹ ≤ η₀)
    (hz : (x:ℝ)⁻¹ ≤ η)
    (count : N = stages (workError τ δ η₀ η))
    (charge : ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K x i)) :
    let L := planned K x a ha U S h N
    Adequate L S (offerLimit K x N) t (workError τ δ η₀ η) ∧
    Tree.levels (cutError τ δ η₀/2) ≤ offerLimit K x N ∧
    L.atDepth 0 ≤ H 0 K x ∧
    (∀ i ≤ N, 4*(2*L.denom (jump h i)) ≤ offerLimit K x i) := by
  have width := width_price (planned K x a ha U S h N) hx hs ax rfl charge
  have wn : N ≤ x^103 := count ▸ stages_le_pow hx ht hd he hz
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
    exact stages_bound r
  exact ⟨⟨hp.trans endle,sub,fun v hv => (cap v hv).trans (P.mono endle),
    le_rfl,rfl,en.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jump_ge h N)) (sq_nonneg _)),
    width N le_rfl,pt⟩,stop,planned_bound hx hs ha U wn charge,width⟩

#print axioms planned_ready
end ConcreteF.TriEnergy.Signed

import SignedCutIntegrate

/-!
# Finite weighted single-place conclusion

The weights may have arbitrarily large total mass. The whole event is
already above a positive level of g, and its mass enters through that
one norm bound. No union estimate over the set of places is used.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {S I : Type*} [Fintype S] [Fintype I]
  {τ u ε β ξ δ : ℝ}

namespace Signed

theorem budget (ht : 0 < τ) (hu : 0 < u) (hb : 0 < β)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (he : 0 ≤ ε) (eh : 10^5 * ε ≤ u*τ*δ)
    (hx : 0 ≤ ξ) (xh : 10 * ξ ≤ β*δ) :
    δ/16 + 4*ξ^2/β^2 + 6720*(δ/10^6 + 450*ε^2/(u^2*τ^2)) < δ := by
  have t : 4*ξ^2/β^2 ≤ δ^2/25 := by
    rw [div_le_iff₀ (by positivity : 0 < β^2)]
    linarith only [pow_le_pow_left₀ (by positivity) xh 2]
  have r : 450*ε^2/(u^2*τ^2) ≤ 450*δ^2/10^10 := by
    rw [div_le_iff₀ (by positivity : 0 < u^2 * τ^2)]
    linarith only [pow_le_pow_left₀ (by positivity) eh 2]
  linarith only [t,r,hd,mul_le_mul_of_nonneg_left hd1 hd.le]

theorem loss_total {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (a : S → I → ℝ)
    (qb : I → ℝ) (hb : 0 < β)
    (norm : wgt w (fun i => (qb i - ∑ j, a j i)^2) ≤ ξ^2) :
    mass w (fun i => β ≤ qb i ∧ (∑ j, a j i) < β/2) ≤ 4 * ξ^2 / β^2 := by
  let P := fun i => β ≤ qb i ∧ (∑ j, a j i) < β/2
  have level (i : I) (hi : P i) : (β/2)^2 ≤ (qb i - ∑ j, a j i)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hi.1,hi.2]) 2
  have b := (mass_energy hw _ level).trans norm
  rw [le_div_iff₀ (by positivity : 0 < β^2)]
  change mass w P * β^2 ≤ _
  linarith only [b]

end Signed

/-- Integrate the two clipping errors and the cut comparison. In applications
a j denotes the common translation average of the signed vector at j. -/
theorem signed_cover (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : I → Prop) (b g qb : I → ℝ) (a : S → I → ℝ)
    (ht : 0 < τ) (hu : 0 < u) (hb : 0 < β)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (he : 0 ≤ ε) (eh : 10^5 * ε ≤ u*τ*δ)
    (hx : 0 ≤ ξ) (xh : 10 * ξ ≤ β*δ)
    (ng : wgt w (fun i => g i ^ 2) ≤ 1)
    (clip : mass w (fun i => τ ≤ b i ∧ τ ≤ g i ∧ qb i < β) ≤ δ/16)
    (norm : wgt w (fun i => (qb i - ∑ j, a j i)^2) ≤ ξ^2)
    (d : Cut S → ℝ) (drift : (𝔼 A, d A ^ 2) ≤ (15 * ε)^2)
    (conflict : ∀ A, d A ≤ u → d (complementCut A) ≤ u →
      mass w (fun i => E i ∧ coveredCut a (β/32) A i) ≤ δ/10^6) :
    mass w (fun i => E i ∧ τ ≤ b i ∧ τ ≤ g i ∧ ∀ j, |a j i| < β/32) < δ := by
  let P₁ (i : I) := τ ≤ b i ∧ τ ≤ g i ∧ qb i < β
  let P₂ (i : I) := β ≤ qb i ∧ (∑ j, a j i) < β/2
  let P₃ (i : I) := E i ∧ τ ≤ g i ∧ β/2 ≤ ∑ j, a j i ∧ ∀ j, |a j i| < β/32
  have lost₁ : mass w P₁ ≤ δ/16 := clip
  have lost₂ : mass w P₂ ≤ 4 * ξ^2 / β^2 := Signed.loss_total hw a qb hb norm
  have P₃bound : mass w P₃ ≤ 1/τ^2 :=
    Signed.level_mass hw g ng ht (fun _ p => p.2.1)
  have lost₃ : mass w P₃ ≤ 6720 * (δ/10^6 + 450*ε^2/(u^2*τ^2)) :=
    Signed.residual hw a P₃bound (fun _ p => p.1) ht hu hd.le d drift conflict hb
      (fun _ p => p.2.2.1) (fun _ p => p.2.2.2)
  apply lt_of_le_of_lt _ (Signed.budget ht hu hb hd hd1 he eh hx xh)
  refine le_trans ?_ (add_le_add (add_le_add lost₁ lost₂) lost₃)
  have un := mass_union_le hw (fun i => P₁ i ∨ P₂ i) P₃
  refine le_trans ?_ (un.trans (add_le_add (mass_union_le hw P₁ P₂) le_rfl))
  apply mass_mono hw
  rintro i ⟨iE,ib,ig,small⟩
  rcases lt_or_ge (qb i) β with lt|ge
  · exact .inl (.inl ⟨ib,ig,lt⟩)
  rcases lt_or_ge (∑ j, a j i) (β/2) with lt'|ge'
  · exact .inl (.inr ⟨ge,lt'⟩)
  exact .inr ⟨iE,ig,ge',small⟩

#print axioms Signed.budget
#print axioms signed_cover
end ConcreteF.TriEnergy

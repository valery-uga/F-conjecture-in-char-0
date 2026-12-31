import LocalEightJoint
import FRMomTests

/-!
# Simultaneous upper bounds for the three sample sizes and all stars
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final
namespace Joint

variable {I V O k : Type*} [Fintype I] [Fintype V] [CommRing O] [Field k]
    {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)}
    {wt : I → ℝ} {W : V → I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

variable (j : Joint G L w d S wt χ W e)
include j

theorem cap_triple :
    ∃ T : V → ℝ, (∀ v, 0 ≤ T v) ∧ (∑ v, T v ≤ 1 + 3 * ∑ v, e v) ∧
    ∀ v (x : Fin 3 → Pt (R v)),
      mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x)) ≤ T v :=
  separate_caps (B := fun v => Fin 3 → Pt (R v)) _
    (fun v _ => mass_nn (j.pieces v) _) j.triple

theorem cap_plane (n : ℕ) :
    ∃ T : V → ℝ, (∀ v, 0 ≤ T v) ∧
      (∑ v, T v ≤ (n : ℝ)^2 / 2 + (n : ℝ) * ∑ v, e v) ∧
    ∀ v (x : Fin n → Pt (R v)),
      mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x)) ≤ T v :=
  separate_caps (B := fun v => Fin n → Pt (R v)) _
    (fun v _ => mass_nn (j.pieces v) _) (j.plane n)

theorem cap_line (n : ℕ) :
    ∃ T : V → ℝ, (∀ v, 0 ≤ T v) ∧
      (∑ v, T v ≤ (n : ℝ) + ((n : ℝ)+1) * ∑ v, e v) ∧
    ∀ v (x u : Pt (R v)) (s : Fin n → R v) (z : Pt (R v)),
      mass (W v) (fun i => allActive (fun a : Option (Fin n) =>
        (L v).colors (χ i) (a.elim z (fun b => linePt x u (s b))))) ≤ T v := by
  let B := fun v => Pt (R v) × Pt (R v) × (Fin n → R v) × Pt (R v)
  let f := fun v (arg : B v) =>
    mass (W v) (fun i => allActive (fun a : Option (Fin n) =>
      (L v).colors (χ i) (a.elim arg.2.2.2
        (fun b => linePt arg.1 arg.2.1 (arg.2.2.1 b)))))
  have nh (v : V) (arg : B v) : 0 ≤ f v arg := mass_nn (j.pieces v) _
  have sum (b : ∀ v, B v) : ∑ v, f v (b v) ≤ (n : ℝ) + ((n : ℝ)+1) * ∑ v, e v :=
    j.line n (fun v => (b v).1) (fun v => (b v).2.1) (fun v => (b v).2.2.1)
      (fun v => (b v).2.2.2)
  obtain ⟨t,ht,hs,hb⟩ := separate_caps f nh sum
  exact ⟨t,ht,hs,fun v x u s z => hb v (x,u,s,z)⟩

omit [∀ v, Fintype (R v)] in
theorem positive (v : V) (i : I) (hi : 0 < W v i) : 0 < wt i :=
  hi.trans_le ((Finset.single_le_sum (f := fun v => W v i) (fun t _ => j.pieces t i)
    (Finset.mem_univ v)).trans (j.under i))

omit [∀ v, Fintype (R v)] in
theorem err_nn (v : V) : 0 ≤ e v := by
  have a := (j.local_small v).up 0
  exact (mass_nn (j.pieces v) _).trans (j.move v _ (a.mono (show d ≤ d+5 by omega)))

variable [∀ v, Nontrivial (R v)]

omit [∀ v, Fintype (R v)] in
theorem stars (v : V) (p : Paint) (x U V' : Pt (R v)) (hb : basis U V') (l m r : R v) :
    mass (W v) (fun i => star (recol p ((L v).colors (χ i))) x U V' l m r) ≤ 8*e v :=
  QuotientLift.star_bound (j.local_small v) (j.pieces v) (j.move v)
    (fun i hi => j.law.excludes_ops j.nonneg j.size i (j.positive v i hi)) p x U V' hb l m r

/-- The sample lengths can be chosen after the finite quotients themselves. -/
theorem sample_caps (N M : ℕ) :
    ∃ T3 Tn Tl : V → ℝ, (∀ v, 0 ≤ T3 v) ∧ (∀ v, 0 ≤ Tn v) ∧ (∀ v, 0 ≤ Tl v) ∧
      (∑ v, T3 v ≤ 1 + 3 * ∑ v, e v) ∧
      (∑ v, Tn v ≤ ((3*N : ℕ) : ℝ)^2 / 2 + ((3*N : ℕ) : ℝ) * ∑ v, e v) ∧
      (∑ v, Tl v ≤ ((2*M : ℕ) : ℝ) + (((2*M : ℕ) : ℝ)+1) * ∑ v, e v) ∧
      ∀ v, SampleTests (W v) (fun i => (L v).colors (χ i)) N M (T3 v) (Tn v) (Tl v) (e v) := by
  obtain ⟨T3,h3,s3,b3⟩ := j.cap_triple
  obtain ⟨Tn,hn,sn,bn⟩ := j.cap_plane (3*N)
  obtain ⟨Tl,hl,sl,bl⟩ := j.cap_line (2*M)
  exact ⟨T3,Tn,Tl,h3,hn,hl,s3,sn,sl,fun v => ⟨b3 v,bn v,bl v,j.stars v⟩⟩

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

theorem sample_bounds (se : ∑ v, e v ≤ 1/2^900) :
    ∃ T3 Tn Tl : V → ℝ, (∀ v, 0 ≤ T3 v) ∧ (∀ v, 0 ≤ Tn v) ∧ (∀ v, 0 ≤ Tl v) ∧
      (∑ v, T3 v ≤ 2) ∧ (∑ v, Tn v ≤ 9*((2:ℝ)^20)^2) ∧ (∑ v, Tl v ≤ 4*(2:ℝ)^60) ∧
      ∀ v, SampleTests (W v) (fun i => (L v).colors (χ i)) (2^20) (2^60)
        (T3 v) (Tn v) (Tl v) (e v) := by
  obtain ⟨T3,Tn,Tl,h3,hn,hl,s3,sn,sl,ht⟩ := j.sample_caps (2^20) (2^60)
  refine ⟨T3,Tn,Tl,h3,hn,hl,s3.trans ?_,sn.trans ?_,sl.trans ?_,ht⟩
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left se
      (by norm_num : (0:ℝ) ≤ 3))).trans (by norm_num)
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left se
      (show (0:ℝ) ≤ ((3*2^20:ℕ):ℝ) by positivity))).trans (by norm_num)
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left se
      (show (0:ℝ) ≤ ((2*2^60:ℕ):ℝ)+1 by positivity))).trans (by norm_num)

end Joint
#print axioms Joint.err_nn
#print axioms Joint.stars
#print axioms Joint.sample_caps
#print axioms Joint.sample_bounds
end ConcreteF.Final

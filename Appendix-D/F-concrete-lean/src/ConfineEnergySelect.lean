import ConfineEnergyBridge

/-! # One common selection for the two named centers -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree ConcreteF.TwoCenter
noncomputable section
namespace ConcreteF.Confine

variable {k J N : Type*} [Field k] {x y z u l : RatFunc k} {w : k} {t α : ℝ}
    {d e : ℕ} {p : Paint} (T : Table k) {W : T.Active → Prop} {o : Offer kˣ J}

abbrev Both (T : Table k) (W : T.Active → Prop) (y z : RatFunc k) (o : Offer kˣ J) (t : ℝ) :=
  Minima T (hom y z) pairWeight (fun _ => indicator T W) o t

theorem bounds (a : Both T W y z o t) (size : mass T.wt W ≤ 1) (ht : 0 < t)
    (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (center : ∀ r ∈ o.center, RatFunc.C (r:k) ∈ opSet w e) (i : Fin 2) :
    FiniteVec T (a.b i) ∧ 0 ≤ a.b i ∧ (∀ v, a.b i v ≤ 1) ∧ rootNorm T (a.b i) ≤ 1 ∧
    (∀ v : T.Point, v.1 ∉ T.expand w (e+2) → a.b i v = 0) ∧
    ∀ r ∈ o.tests, rootNorm T (shift T (dilation (centers y z i) r) (a.b i)-a.b i) ≤ 4*t := by
  have hf : ∀ _ : Fin 2, FiniteVec T (indicator T W) := fun _ => finiteVec_indicator T W
  have pos : 0 ≤ a.b := average_nonnegative T (hom y z) a.first.1 Subtype.val
    (fun _ => indicator_nonnegative T W)
  refine ⟨a.b_finite hf i,pos i,?_,?_,?_,?_⟩
  · intro v
    exact a.first.1.le (f := fun r => shift T (hom y z i r.val) (indicator T W) v) (fun _ => flag_le _)
  · refine (rootNorm_mix_shift_le T a.first.1 (fun r => hom y z i r.val) (hf i)).trans ?_
    rw [rootNorm,sqNorm_indicator]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using size⟩
  · have small : centers y z i ∈ opSet w e := by fin_cases i; exact hy; exact hz
    apply mix_support T a.p (fun r => shift T (hom y z i r.val) (indicator T W))
    exact fun r => shift_support T (dilation_small small (center r.val r.property))
      _ (indicator_support T W)
  intro r hr
  let v := move T (hom y z) r a.b - a.b
  have dr : familySq T pairWeight v ≤ (2*t)^2 :=
    sq_of_norm pairWeight_law.nn (a.drift pairWeight_law.nn hf ht.le r hr)
  have rem : pairWeight i * sqNorm T (v i) ≤ familySq T pairWeight v :=
    Finset.single_le_sum (f := fun j => pairWeight j * sqNorm T (v j))
      (fun j _ => mul_nonneg (pairWeight_law.nn j) (sqNorm_nn _ _)) (Finset.mem_univ i)
  change rootNorm T (v i) ≤ 4*t
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have bound := rem.trans dr
  rw [pairWeight] at bound
  linarith only [bound,sq_nonneg t]

theorem pick_both [CharZero k] (test : T.tests w d)
    (expanded : (T.expand w d).card ≤ 2*T.core.card)
    (hl : l ≠ 0) (px : x ∈ sectionPlane u l) (py : y ∈ sectionPlane u l) (pz : z ∈ sectionPlane u l)
    (hx : x ∈ opSet w e) (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (lim : e+4 ≤ d) (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t)
    (small : t ≤ (α^3/2^15)/1024) (sub : ∀ i, W i → named T w e p x y z i)
    (offers : N → Offer kˣ J) {L : Finset kˣ} (tree : Reaches offers (levels t) L)
    (arith : ∀ n, RowInput T (offers n) w e t) :
    ∃ n, ∃ a : Both T W y z (offers n) t, mass T.wt (fun r => W r ∧
      ∀ i, a.b i (row T T.core r) < (α^3/2^15)/4) < α := by
  have size := size_bound T test hl px py pz hx hy hz ((Nat.le_add_right _ _).trans lim) sub
  have hf : ∀ _ : Fin 2, FiniteVec T (indicator T W) := fun _ => finiteVec_indicator T W
  have unit := (indicator_norm T pairWeight_law W).trans_le size
  obtain ⟨n,⟨a⟩⟩ := selection (hom y z) pairWeight_law.nn hf unit ht offers tree
  refine ⟨n,a,?_⟩
  let A := fun r => W r ∧ ∀ i, a.b i (row T T.core r) < (α^3/2^15)/4
  have sub' : ∀ i, A i → W i := fun _ h => h.1
  obtain ⟨q,hq⟩ := a.positive pairWeight_law.nn hf unit ht zero_le_one
    (Confine.transfer T y z (arith n)) (h := fun _ => indicator T A)
    (fun _ => indicator_nonnegative T A) (fun _ => indicator_mono T sub')
  have b : familyPair T pairWeight a.b (fun _ => indicator T A) ≤ (α^3/2^15)/4 := by
    apply pairWeight_law.le
    intro i
    exact (indicator_estimate T (a.b_finite hf i) (A := A) (τ := (α^3/2^15)/4)
      (fun r hr => (hr.2 i).le)).trans (mul_le_of_le_one_right (by positivity)
        ((mass_mono T.wt_nn sub').trans size))
  apply lt_of_not_ge
  intro fail
  have lower := test_lower T test expanded hl px py pz hx hy hz lim ha ha1 small q
    (W := A) (fun i hi => sub i hi.1) fail
  have gg := lower.trans hq
  linarith only [b,small,gg,pow_pos ha 3]

#print axioms pick_both
#print axioms bounds
end ConcreteF.Confine

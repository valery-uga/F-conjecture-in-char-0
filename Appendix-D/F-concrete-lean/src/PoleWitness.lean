import PoleReturn

/-!
# Many-poles estimate on active rows of the fixed table

When neither endpoint color reappears off the constant line in the
child, the base witness has a known coverage threshold. Choose the
number of poles and the affine accuracy using this threshold.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.ManyPole

set_option maxHeartbeats 750000
set_option maxRecDepth 3400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def count (u : ℕ) := u^36
def level (u : ℕ) := 1/(16*(u:ℝ)^4)
def budget (u : ℕ) := (u:ℝ)⁻¹/2 * (level u)^2

variable {u a b d : ℕ}

theorem rates (hu : 2048 ≤ u) (ha : 3*count u ≤ a) :
    0 < level u ∧ 0 < budget u ∧ budget u ≤ 1 ∧
    2 ≤ (count u:ℝ)*error (budget u) ∧ 3*(a:ℝ)⁻¹ ≤ error (budget u)/2 := by
  have big : (2048:ℝ) ≤ u := by exact_mod_cast hu
  have up : (0:ℝ) < u := by linarith
  have lp : 0 < level u := by unfold level; positivity
  have bp : 0 < budget u := by unfold budget; positivity
  have one : level u ≤ 1 := by
    rw [level,div_le_iff₀ (by positivity),one_mul]
    have v : (2048:ℝ)^4 ≤ (u:ℝ)^4 := by gcongr
    linarith only [v]
  have b1 : budget u ≤ 1 := by
    have h : (u:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact mul_le_one₀ (by linarith) (sq_nonneg _) (pow_le_one₀ lp.le one)
  have enough : 2 ≤ (count u:ℝ)*error (budget u) := by
    have v : (2048:ℝ)^9 ≤ (u:ℝ)^9 := by gcongr
    unfold count error budget level
    push_cast
    field_simp
    linarith only [v]
  have ep : 0 < error (budget u) := by unfold error; positivity
  have pos : 0 < count u := by unfold count; positivity
  have ap : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  refine ⟨lp,bp,b1,enough,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ ap]
  have more := mul_le_mul_of_nonneg_right
    (show (3:ℝ)*count u ≤ a by exact_mod_cast ha) ep.le
  linarith only [enough,more]

variable {T : Table Ground} {m : Posn Ground} {c : Ground} {s : Fin (count u) → Ground}

theorem on_active (hu : 2048 ≤ u) (ua : u ≤ a) (ha : 3*count u ≤ a) (ba : b+7 ≤ a)
    (hm : small omegaK a m) (hd : E (P a) ≤ d) (test : T.tests omegaK d)
    (volume : (T.expand omegaK d).card ≤ 2*T.core.card)
    (hc : RatFunc.C c ∈ opSet omegaK b)
    (hs : ∀ i, RatFunc.C (s i) ∈ opSet omegaK b) (inj : Function.Injective s)
    (nz : ∀ i, s i ≠ 0) (p : Paint) (D : ℕ) :
    mass T.wt (fun i => Child.Witness.event T m (E (P a)) p i ∧
      exceptional T m p omegaK c D b s (row T T.core i)) ≤ (u:ℝ)⁻¹ := by
  obtain ⟨lp,bp,b1,num,acc⟩ := rates hu ha
  obtain ⟨f,hf,range,norm,covering,drift⟩ :=
    Child.Witness.obtain_affine hu ua hm hd test volume p
  have dr : near T m omegaK (b+6) f (error (budget u)) := by
    intro r v hr hv
    rw [← rootNorm_inv_sub,inverse]
    have hn : RatFunc.C (-v) ∈ opSet omegaK a := by
      rw [map_neg]
      exact opSet_mono _ ba (opSet_neg hv)
    exact (drift _ _ hn (opSet_mono _ (by omega) hr)).trans acc
  have h := poles p D hc hs inj nz bp b1 num hf norm dr
  let W := exceptional T m p omegaK c D b s
  have high : mass T.wt (fun i => W (row T T.core i) ∧ level u ≤ f (row T T.core i)) ≤
      (u:ℝ)⁻¹/2 := by
    apply le_of_mul_le_mul_right _ (pow_pos lp 2)
    exact (restrict_high hf (fun i => (range i).1) W lp).trans h.le
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn covering high).trans_eq (by ring))
  rintro i ⟨ev,bad⟩
  rcases lt_or_ge (f (row T T.core i)) (level u) with lo|hi
  · exact .inl ⟨ev,lo⟩
  exact .inr ⟨bad,hi⟩

#print axioms rates
#print axioms on_active
end ConcreteF.ManyPole

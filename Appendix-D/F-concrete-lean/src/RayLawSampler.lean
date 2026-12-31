import RayLaw
import StarsScalarCost
import RayPatternSetup

/-!
# Constructing the additive and reciprocal samples of Note D, section 5

The movement test on V is imposed at the input pair depth. Only after
choosing V do we request affine invariance for Y at the larger depth
needed for divisions by differences of two elements of V.
-/
open scoped Classical BigOperators
open ConcreteF.RayLaw ConcreteF.RayMatrix
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.RayPattern
set_option maxHeartbeats 900000
set_option maxRecDepth 3600

variable {k : Type*} [Field k] {x t n : ℕ} {κ ε : ℝ}

def samplerDepth (x : ℕ) := E (E (E (E (E x))))

private theorem scalar_room (hx : 100 ≤ x) : 2*x+6 ≤ P x ∧ P x + 3 ≤ E x := by
  have lo : x^2 ≤ P x := Row.Sc.pow_le_P hx (by decide)
  have step : 100*x ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx
  have hi : P x ≤ P (height x) := P.mono (le_height x)
  exact ⟨by omega, (Nat.add_le_add_right hi _).trans (room hx)⟩

private theorem v_room (hx : 100 ≤ x) : P (height (P x)) + 1 ≤ E x := by
  have y := hx.trans (P.grows _)
  have hs : 100*height (P x) ≤ P (P (P x)) := Motions.Split.step_power y
  have l := P.mono (show height (P x) ≤ P (P (P x)) by omega)
  have k := (scalar_room (y.trans ((P.grows _).trans ((P.grows _).trans (P.grows _))))).1
  have count : 5 ≤ x^x := (show 5 ≤ x by omega).trans (Nat.le_self_pow (by omega) _)
  have fin : P (P (P (P (P x)))) ≤ E x :=
    ExplicitCurve.repeat_size P P (ExplicitCurve.srefl _) count (le_refl x)
  omega

private theorem move_cost (hx : 100 ≤ x) (hn : n ≤ x) (hk : (x:ℝ)⁻¹ ≤ κ) :
    (n:ℝ)*(2*(P x:ℝ))⁻¹ ≤ κ/2 := by
  have l : n*x ≤ P x := by
    refine (Nat.mul_le_mul_right x hn).trans ?_
    rw [← sq]
    exact Row.Sc.pow_le_P hx (by decide)
  have xr : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have pr : 0 < (P x:ℝ) := by exact_mod_cast (show 0 < P x from lt_of_lt_of_le (by omega) (P.grows x))
  have lr : (n:ℝ)*x ≤ P x := by exact_mod_cast l
  refine le_trans ?_ (div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  nlinarith only [lr]

private def nonzeroScalars (w : k) (d : ℕ) : Finset k :=
  ((opSet w d).preimage RatFunc.C RatFunc.C_injective.injOn).filter (· ≠ 0)

private theorem mem_nonzero {w : k} {r : k} {d : ℕ} :
    r ∈ nonzeroScalars w d ↔ r ≠ 0 ∧ Cheap w d r := by
  rw [nonzeroScalars,Finset.mem_filter,Finset.mem_preimage,and_comm]
  rfl

theorem sampler [CharZero k] (w : k) (hx : 100 ≤ x) (ht : t ≤ x) (hn : n ≤ x)
    (hk : (x:ℝ)⁻¹ ≤ κ) (he : (x:ℝ)⁻¹ ≤ ε) :
    ∃ (V : Finset k) (Y : Law k) (Xi : Finset k),
      Sampler w t (E x) n V Y Xi κ ε ∧
      4*x ≤ V.card ∧ V.card ≤ P (E x) ∧
      (∀ y ∈ Y.support, Cheap w (samplerDepth x) y) ∧
      (∀ r ∈ Xi, r ≠ 0 ∧ Cheap w (samplerDepth x) r) ∧
      (∀ r ≠ 0, Cheap w (E x) r → Scale Y ε r) := by
  have hp := hx.trans (P.grows _)
  have hx₁ := hx.trans (E.grows _)
  have hx₂ := hx₁.trans (E.grows _)
  have pay := (scalar_room hx).1
  have ypay := scalar_room hx₁
  have nle := hn.trans (E.grows x)
  have dy : E x+6+n ≤ E (E x) := by omega
  have eps : (E (E x):ℝ)⁻¹ ≤ ε := by
    refine le_trans ?_ he
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast (E.grows x).trans (E.grows _))
  obtain ⟨V,_,large,depth,move⟩ := additive w hp
  have dv (v : k) (hv : v ∈ V) : Cheap w (E x) v :=
    opSet_mono _ (v_room hx) (depth v hv).2
  have cnt : V.card ≤ P (E x) := count hx₁ RatFunc.C_injective dv
  obtain ⟨Y,ys,_,aff⟩ := Law.affine w hx₂
  have sy := (scalar_room (hx₂.trans ((E.grows _).trans (E.grows _)))).2
  have prev := P.grows (E (E (E (E x))))
  have inc : E (E (E (E x))) + 1 ≤ samplerDepth x := by unfold samplerDepth; omega
  refine ⟨V,Y,nonzeroScalars w (samplerDepth x),?_,(Nat.mul_le_mul_left 4 (P.grows x)).trans large,
    cnt,fun y hy => opSet_mono _ (E.grows _) (ys _ hy),
    fun _ hr => mem_nonzero.mp hr,?_⟩
  · refine ⟨ht.trans (E.grows x),⟨_,by positivity,move_cost hx hn hk,?_⟩,dv,?_,?_⟩
    · intro a ha f hf
      exact move _ (ha.rise (by omega)) f hf
    · intro a ha f hf
      have j := (aff 1 a one_ne_zero (cheap_one _ _) (ha.rise dy) f hf).trans eps
      simpa only [one_mul] using j
    intro r hr a ha nz
    have ra : Cheap w (E (E (E (E x)))) r := ys r hr
    exact mem_nonzero.mpr ⟨nz,(ra.add (ha.rise (dy.trans ((E.grows _).trans (E.grows _))))).rise inc⟩
  intro r nz hr f hf
  have j := (aff r 0 nz (hr.rise (E.grows _)) (cheap_zero _ _) f hf).trans eps
  simpa only [add_zero] using j

#print axioms sampler
end ConcreteF.RayPattern

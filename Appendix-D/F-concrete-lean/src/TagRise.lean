import TagScalar

/-! Continuation estimates with a variable tail. A fresh family may need
to pay for a whole list of remaining constructions before its tests return. -/
open ExplicitCurve
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4500
set_option maxHeartbeats 900000
private opaque hideTail (s : Size) : {b // b = s} := ⟨s,rfl⟩

def rise (K : Size) (i : ℕ) : Size := (hideTail (H i K)).val
variable (K : Size)
theorem rise_eq (i : ℕ) : rise K i = H i K := (hideTail _).property
theorem rise_order {a b : ℕ} (h : a ≤ b) : rise K a ≤ rise K b := by
  rw [rise_eq,rise_eq]
  exact levels_mono h _
theorem rise_ge (i : ℕ) : jump i ≤ rise K i := by
  rw [jump_eq,rise_eq]
  exact (H i).mono K.grows
theorem rise_budget (i x : ℕ) {m : ℕ} (h : m ≤ count x) :
    repeatFn (rise K i).eval m x ≤ rise K (i+1) x := by
  rw [rise_eq,rise_eq]
  have hi := repeat_size (H i K) (H i K) (srefl _) h (Nat.le_refl x)
  have step := (H i).pays (H i K) x
  have bigger := repeat_level (H i) (srefl K) (two_le_count x) x
  exact Nat.le_trans hi (Nat.le_trans step bigger)
theorem rise_comp {a b c x : ℕ} (ha : a < c) (hb : b < c) :
    rise K a (rise K b x) ≤ rise K c x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt ha))
  exact ((rise_order K (Nat.le_of_lt_succ ha) _).trans
    ((rise K i).mono (rise_order K (Nat.le_of_lt_succ hb) x))).trans
      (rise_budget K i x (two_le_count _))
theorem rise_after {a b c x : ℕ} (ha : a < c) (hb : b < c) :
    rise K a (jump b x) ≤ rise K c x :=
  ((rise K a).mono (rise_ge K b x)).trans (rise_comp K ha hb)
theorem rise_before {a b c x : ℕ} (ha : a < c) (hb : b < c) :
    jump a (rise K b x) ≤ rise K c x :=
  (rise_ge K a _).trans (rise_comp K ha hb)
theorem rise_next {i j : ℕ} (h : i ≤ j) (y : ℕ) :
    H i (rise K j) y ≤ rise K (j+1) y := by
  rw [rise_eq,rise_eq]
  exact (levels_mono h (H j K) y).trans (repeat_level (H j) (srefl K) (two_le_count y) y)
theorem rise_prep {x i j : ℕ} (h : 100 ≤ x) (ij : i < j) :
    rise K i x + 9 ≤ rise K j x :=
  (SecondChart.plus_nine (h.trans ((rise K i).grows _))).trans
    ((P_le_jump i _).trans (rise_before K ij ij))
theorem rise_later (l b : ℕ) : H 6 (rise K l) b ≤ rise K (l+7) b :=
  ((H 6).mono (rise_order K (Nat.le_add_right l 6)) b).trans (rise_next K (by omega) _)
theorem rise_round {i x : ℕ} {z : ℕ} (h : z ≤ rise K i x) : E z ≤ rise K (i+1) x :=
  (E.mono h).trans ((E_le_jump i _).trans (rise_before K (by omega) (by omega)))

#print axioms rise_comp
end ConcreteF.Windows

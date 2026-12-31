import PoleDepth

/-!
# One clear translated pole suffices for a whole path

The list of offsets is injective. An index of a clear pole determines
n, and the same pole is used at all n steps.
-/
open scoped Classical
open ConcreteF.SecondChart
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole.Ray

variable {k : Type*} [Field k] {w c q s y y' z h t δ : k} {b d n j N : ℕ}

def list (q h t δ : k) (N : ℕ) (i : Fin N) :=
  offset q (stride h t δ (i.val+1))

theorem offsets_ne (ok : valid y z q h t δ N) (i : Fin N) : list q h t δ N i ≠ 0 :=
  div_ne_zero (ok _ (Nat.succ_pos _) i.isLt).1 (ok _ (Nat.succ_pos _) i.isLt).2.1

theorem offset_inj {a r : k} (ua : 1-q*a ≠ 0) (ur : 1-q*r ≠ 0)
    (e : offset q a = offset q r) : a = r := by
  have a := (div_eq_div_iff ua ur).mp e
  linear_combination a

variable [CharZero k]

theorem stride_eq (nd : δ ≠ 0) (pos : 0 < n) :
    (n:k)*δ*stride h t δ n = t-h :=
  mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') nd)

theorem offsets_inj (ok : valid y z q h t δ N) (nd : δ ≠ 0) :
    Function.Injective (list q h t δ N) := by
  intro i j eq
  have a := ok _ (Nat.succ_pos _) i.isLt
  have v := ok _ (Nat.succ_pos _) j.isLt
  have same := offset_inj a.2.1 v.2.1 eq
  have e := stride_eq (t := t) (h := h) nd (Nat.succ_pos j.val)
  rw [← same] at e
  have z := (stride_eq (t := t) (h := h) nd (Nat.succ_pos i.val)).trans e.symm
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R:=k)
    (mul_right_cancel₀ nd (mul_right_cancel₀ a.1 z))))

omit [CharZero k] in
theorem next (h δ s : k) (j : ℕ) :
    amplitude h δ s (j+1) = amplitude h δ s j + δ*s := by
  unfold amplitude
  push_cast
  ring

variable {χ : RatFunc k → Fin 4}

theorem path (data : Data w b y y' z c q h) (ht : low w b t)
    (ok : valid y z q h t (y'-y) N) (nd : y'-y ≠ 0) (cap : N ≤ b)
    (rule : QuartetsOn (opSet w d) χ) (le : b+15 ≤ d)
    (hz : χ (C z) = 3) (hy : χ (C y) = 2) (hy' : χ (C y') = 2)
    (origin : free χ w (b+15) c)
    (i : Fin N) (target : free χ w (b+15) (c+list q h t (y'-y) N i)) :
    χ (point z c q h) = χ (point z c q t) := by
  let n := i.val+1
  let s := stride h t (y'-y) n
  have lo : 1 ≤ n := Nat.succ_pos _
  have hi : n ≤ N := i.isLt
  have hs := data.size ht (hi.trans cap)
  obtain ⟨_,den,hj⟩ := ok n lo hi
  have all (j : ℕ) (jj : j ≤ n) :
      χ (point z c q h) = χ (point z c q (amplitude h (y'-y) s j)) := by
    induction j with
    | zero => simp [amplitude]
    | succ j ih =>
      have l := Nat.le_of_succ_le jj
      refine (ih l).trans ?_
      have a := hj j (l.trans hi)
      have a' := (hj (j+1) (jj.trans hi)).1
      have mem := data.pt hs ((jj.trans hi).trans cap)
      rw [next] at a' mem ⊢
      exact propagate rule origin target le (data.center.up (by omega))
        (data.first.up (by omega)) (data.second.up (by omega)) hz hy hy' den a.1 a' a.2
        (data.pt hs ((l.trans hi).trans cap)) mem (data.aux hs ((l.trans hi).trans cap) den)
  have last : amplitude h (y'-y) s n = t := by
    rw [amplitude,show s = _ from rfl,stride_eq nd lo,add_sub_cancel]
  exact (all n le_rfl).trans (congrArg (fun u => χ (point z c q u)) last)

#print axioms path
#print axioms offsets_inj
end ConcreteF.ManyPole.Ray

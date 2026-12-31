import Intervals
import ChartNetStage
import FolnerBridgeStages

/-!
# Common observation intervals selected inside the explicit depth

Every intermediate point of bounded arithmetic depth is included at once.
Thus the upper endpoint of a sufficiently long interval includes all the
labels that a later choice of certificates at any interior stage can use.
-/
open scoped Classical BigOperators
open ExplicitCurve (P E count)
open RationalSections RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Windows

def scalars (n : ℕ) : Finset Ground :=
  (opSet omegaK n).preimage RatFunc.C RatFunc.C_injective.injOn

def points (n : ℕ) := (scalars n) ×ˢ (scalars n)
def plane (n : ℕ) := (points n).image sec

theorem mem_points {n : ℕ} (x : Pt Ground) :
    x ∈ points n ↔ Bdd omegaK n x := by
  simp only [points,Finset.mem_product,scalars,Finset.mem_preimage,Bdd]

theorem points_mono {m n : ℕ} (mn : m ≤ n) : points m ⊆ points n := by
  intro x hx
  exact (mem_points x).mpr (((mem_points x).mp hx).mono mn)

theorem plane_mono {m n : ℕ} (mn : m ≤ n) : plane m ⊆ plane n :=
  Finset.image_mono sec (points_mono mn)

theorem plane_depth (n : ℕ) : plane n ⊆ opSet omegaK (n+2) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact ((mem_points p).mp hp).sec_mem

set_option exponentiation.threshold 8192 in
theorem start_p : primeP ≤ start := by
  have h : 2^1279 - 1 ≤ (2:ℕ)^4096 :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by decide))
  exact h.trans start_large

def Outer (x : ℕ) := start ≤ x ∧ x ≤ depth 800002
def Inner (x y : ℕ) := base x ≤ y ∧ inside y ≤ horizon x

theorem Outer.large {x : ℕ} (h : Outer x) : primeP ≤ x := start_p.trans h.1

theorem Outer.bit {x : ℕ} (h : Outer x) : 2^32 ≤ x :=
  (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 32 ≤ 4096)).trans
    (start_large.trans h.1)

theorem first_ge (x : ℕ) : x ≤ first x := (jump 100000).grows _
theorem base_ge (x : ℕ) : first x ≤ base x := first_ge _
theorem base_p (x : ℕ) : P (first x) ≤ base x := P_le_jump _ _
theorem late_ge (y : ℕ) : y ≤ late y := (jump 70000).grows _
theorem middle_ge (y : ℕ) : y ≤ middle y := (jump 10000).grows _

theorem Inner.early {x y : ℕ} (h : Inner x y) : first x ≤ y := (base_ge x).trans h.1
theorem Inner.startAt {x y : ℕ} (h : Inner x y) : x ≤ y := (first_ge x).trans h.early
theorem Inner.mid {x y : ℕ} (h : Inner x y) : middle y ≤ horizon x :=
  (middle_le _).trans ((E.grows _).trans ((late_smaller _).trans h.2))

theorem bounded_late {x y : ℕ} (hx : Outer x) (hy : Inner x y) : late y ≤ depth 999993 :=
  (E.grows _).trans ((late_smaller _).trans (inside_room (hy.2.trans (jump_order (by decide : 400000 ≤ 800000) x)) hx.2))

theorem inner_steps {x j : ℕ} (hx : 2^32 ≤ x) (hj : j ≤ P (first x)) :
    2^30 * (j+1) ≤ count (base x) := by
  set n := base x
  have yn : 2^32 ≤ n := hx.trans ((first_ge x).trans (base_ge _))
  have mn : j ≤ n := hj.trans (base_p x)
  have r : 2^31 * n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ ((by decide : 2^31 ≤ (2:ℕ)^32).trans yn)
  have r' : n^2 ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : n^20 ≤ P n := Motions.Split.power_le _
  unfold count
  exact (show 2^30 * (j+1) ≤ 2^31*n by omega).trans
    (r.trans (r'.trans (b.trans ((Budget.ground_le_E _).trans (Nat.le_succ _)))))

variable (T : Table Ground)

def childAt (x : ℕ) (i : T.Active) := horizontal (plane x) (T.colors i)
def regularAt (y : ℕ) (i : T.Active) := Cert (plane y) (T.colors i)

def OuterQuiet (x : ℕ) : Prop :=
  mass T.wt (fun i => childAt T (out x) i ∧ ¬childAt T x i) ≤ allowance

def InnerQuiet {J : Type*} [Fintype J] (B : J → T.Active → Prop) (y : ℕ) : Prop :=
  (∑ j, mass T.wt (fun i => B j i ∧ regularAt T (inside y) i ∧ ¬regularAt T y i)) ≤ allowance

theorem choose_outer (core : Core T) : ∃ x, Outer x ∧ OuterQuiet T x := by
  let O := fun j => childAt T (run 800000 start j)
  have inc (j) (i) (hit : O j i) : O (j+1) i :=
    horizontal_mono hit (plane_mono (run_mono _ _ _))
  have bd (j) : mass T.wt (O j) ≤ 1 :=
    horizontal_mass core.tests _
  obtain ⟨j,hj,h⟩ := outer_stage T.wt_nn O inc bd
  exact ⟨_, ⟨run_grows 800000 start j,out_end hj.le⟩,h⟩

theorem choose_inner {J : Type*} [Fintype J] {x : ℕ} (hx : 2^32 ≤ x)
    (B : J → T.Active → Prop) (hb : ∀ j, mass T.wt (B j) ≤ 1)
    (hj : Fintype.card J ≤ P (first x)) :
    ∃ y, Inner x y ∧ InnerQuiet T B y := by
  let O := fun j => regularAt T (run 300000 (base x) j)
  have inc (j) (i) (hit : O j i) : O (j+1) i :=
    hit.mono (plane_mono (run_mono _ _ _))
  obtain ⟨j,hj',h⟩ := inner_stage T.wt_nn B O inc hb
  have hstep := inside_end ((Nat.succ_le_of_lt hj').trans (inner_steps hx hj))
  exact ⟨_,⟨run_grows 300000 (base x) j,hstep⟩,h⟩

#print axioms inner_steps
#print axioms choose_outer
#print axioms choose_inner
end ConcreteF.Windows

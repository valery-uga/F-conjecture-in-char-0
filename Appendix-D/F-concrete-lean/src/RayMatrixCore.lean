import VecTreeLaw

/-!
# A finite covering argument for weighted kernel operators

Rather than choosing a singular basis, successive steps subtract
one rank-one matrix. Every detecting test has sup norm at most one.
It therefore decreases the second moment of the kernel by at least
the second moment of its image. Store the scalar coefficient of each
step at mesh 1/D. A quadratic inequality charges the rounding error
against precisely the decrease of each row's second moment.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.RayMatrix

def UnitBound {A : Type*} (a : A → ℝ) := ∀ i, |a i| ≤ 1

abbrev Cells (D n : ℕ) := Fin n → Fin (2*D+1)

def stamp (D : ℕ) (x : ℝ) : Fin (2*D+1) :=
  ⟨min ⌊(x+1)*D⌋₊ (2*D),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem stamp_value {D : ℕ} {x : ℝ} (hx : |x| ≤ 1) :
    (stamp D x).val = ⌊(x+1)*D⌋₊ := by
  have u : (x+1)*D ≤ ↑(2*D:ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (Nat.cast_nonneg _)
  exact min_eq_left (Nat.floor_le_of_le u)

theorem stamp_close {D : ℕ} (hd : 0 < D) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (eq : stamp D x = stamp D y) : |x-y| ≤ (D:ℝ)⁻¹ := by
  have e := congrArg Fin.val eq
  rw [stamp_value hx,stamp_value hy] at e
  have h (z : ℝ) (hz : |z| ≤ 1) : ⌊(z+1)*D⌋₊ ≤ (z+1)*D :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hz).1]) (Nat.cast_nonneg _))
  have a := Nat.lt_floor_add_one ((x+1)*D)
  have b := Nat.lt_floor_add_one ((y+1)*D)
  rw [e] at a
  rw [← e] at b
  rw [inv_eq_one_div,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  rw [show |x-y| * D = |(x-y)*D| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D)],abs_le]
  constructor <;> linarith only [a,b,h x hx,h y hy]

variable {B Y : Type*} [Fintype B] [Fintype Y]
  {q : B → ℝ} {p : Y → ℝ} {D : ℕ} {δ : ℝ}

def dot (q : B → ℝ) (u v : B → ℝ) := wgt q (fun i => u i * v i)
def energy (q : B → ℝ) (u : B → ℝ) := wgt q (fun i => (u i)^2)

omit [Fintype Y] in
def image (q : B → ℝ) (K : Y → B → ℝ) (a : B → ℝ) (y : Y) := dot q (K y) a
omit [Fintype Y] in
def rowSq (q : B → ℝ) (K : Y → B → ℝ) (y : Y) := energy q (K y)

omit [Fintype Y] in
def residual (q : B → ℝ) (K : Y → B → ℝ) (u : B → ℝ) (y : Y) (i : B) :=
  K y i - image q K u y * u i

theorem dot_bound (hq : IsLaw q) {u a : B → ℝ} (hu : UnitBound u) (ha : UnitBound a) :
    |dot q u a| ≤ 1 := by
  refine (abs_wgt hq _).trans (hq.le (fun i => ?_))
  rw [abs_mul]
  exact mul_le_one₀ (hu _) (abs_nonneg _) (ha _)

theorem energy_nn (hq : IsLaw q) (a : B → ℝ) : 0 ≤ energy q a :=
  wgt_nn hq.nn (fun _ => sq_nonneg _)

theorem energy_bound (hq : IsLaw q) {u : B → ℝ} (hu : UnitBound u) :
    energy q u ≤ 1 :=
  hq.le fun i => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hu _)

omit [Fintype Y] in
theorem residual_energy (hq : IsLaw q) (K : Y → B → ℝ) {u : B → ℝ} (hu : UnitBound u)
    (y : Y) :
    rowSq q (residual q K u) y + (image q K u y)^2 ≤ rowSq q K y := by
  let c := image q K u y
  have h : rowSq q (residual q K u) y =
      rowSq q K y - 2*c*dot q (K y) u + c^2*energy q u := by
    unfold rowSq energy dot
    rw [← mul_wgt,← mul_wgt,← wgt_sub,← wgt_add]
    apply wgt_congr
    intro i
    unfold residual
    dsimp only [c]
    ring
  have s := mul_le_mul_of_nonneg_left (energy_bound hq hu) (sq_nonneg c)
  rw [h]
  change rowSq q K y - 2*c*c + c^2*energy q u + c^2 ≤ _
  linarith only [s]

omit [Fintype Y] in
theorem residual_image (q : B → ℝ) (K : Y → B → ℝ) (u a : B → ℝ) (y : Y) :
    image q (residual q K u) a y =
      image q K a y - image q K u y * dot q u a := by
  simp only [image,dot,residual,sub_mul,mul_assoc,wgt_sub,mul_wgt]

theorem trace_step (hq : IsLaw q) (hp : IsLaw p) (K : Y → B → ℝ)
    {u : B → ℝ} (hu : UnitBound u) :
    wgt p (rowSq q (residual q K u)) + energy p (image q K u) ≤ wgt p (rowSq q K) := by
  unfold energy
  rw [← wgt_add]
  exact wgt_mono hp.nn (residual_energy hq K hu)

theorem residual_test (hq : IsLaw q) (hp : IsLaw p) (K : Y → B → ℝ)
    {u : B → ℝ} (hu : UnitBound u) (hd : 0 < D) {a b : B → ℝ}
    (ha : UnitBound a) (hb : UnitBound b)
    (eq : stamp D (dot q u a) = stamp D (dot q u b)) (z : Y → ℝ) :
    let Q := residual q K u
    wgt p (fun y => 2*z y*(image q K a y-image q K b y) - (z y)^2*rowSq q K y) ≤
    wgt p (fun y => 2*z y*(image q Q a y-image q Q b y) - (z y)^2*rowSq q Q y) +
      ((D:ℝ)⁻¹)^2 := by
  intro Q
  have v := pow_le_pow_left₀ (abs_nonneg _)
    (stamp_close hd (dot_bound hq hu ha) (dot_bound hq hu hb) eq) 2
  rw [sq_abs] at v
  rw [← hp.const (((D:ℝ)⁻¹)^2),← wgt_add]
  apply wgt_mono hp.nn
  intro y
  unfold Q
  rw [residual_image,residual_image]
  linarith only [v,sq_nonneg (z y * image q K u y - (dot q u a - dot q u b)),
    mul_le_mul_of_nonneg_left (residual_energy hq K hu y) (sq_nonneg (z y))]

#print axioms residual_test
end ConcreteF.RayMatrix

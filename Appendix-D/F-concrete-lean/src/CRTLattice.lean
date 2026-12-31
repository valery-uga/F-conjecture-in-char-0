import CRTLatticeFinite

/-!
# A partition into arithmetic cells

At the finite places the coordinates range over the coefficient field itself.
No completed points are needed for this finite-coordinate statement. At
infinity we use real coordinates on the rational power basis, so the
fundamental parallelepiped is the ordinary half-open unit cube.
-/
open scoped Classical NumberField
open NumberField
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
attribute [local irreducible] ConcreteF.dimD

abbrev Point (P : Finset Place) := Arch × (↥P → Ground)

/-- The diagonal embedding scaled by 1/N at infinity only. -/
def map (P : Finset Place) (N : ℕ) : Ground →+ Point P where
  toFun x := (fun i => coordinates x i / N, fun _ => x)
  map_zero' := by
    apply Prod.ext
    · funext i
      simp [coordinates]
    · exact funext fun _ => rfl
  map_add' x y := by
    apply Prod.ext
    · funext i
      exact (congrArg (· / (N:ℝ)) (coordinates_add x y i)).trans (add_div _ _ _)
    · exact funext fun _ => rfl

def Cell (P : Finset Place) (M N : ℕ) (z : Point P) :=
  (∀ i, 0 ≤ z.1 i ∧ z.1 i < (M:ℝ)/N) ∧ ∀ v, valAt v.val (z.2 v) ≤ valAt v.val M

def Label (P : Finset Place) (M N : ℕ) (z : Point P) (x : Ground) :=
  IntegralAway P x ∧ Cell P M N (z - map P N x)

/-- The archimedean half-open test, with its exact endpoint convention. -/
theorem interval {M N : ℕ} (hm : 0 < M) (hn : 0 < N) (y c : ℝ) (j : ℤ) :
    (0 ≤ y - (c+(M:ℝ)*j)/N ∧ y - (c+(M:ℝ)*j)/N < (M:ℝ)/N) ↔
      ⌊((N:ℝ)*y-c)/M⌋ = j := by
  have m := (Nat.cast_pos (α := ℝ)).mpr hm
  have n := (Nat.cast_pos (α := ℝ)).mpr hn
  have e : y - (c+(M:ℝ)*j)/N = ((N:ℝ)*y-(c+M*j))/N := by
    rw [sub_div,mul_div_cancel_left₀ _ n.ne']
  rw [e, Int.floor_eq_iff, le_div_iff₀ n, zero_mul, div_lt_div_iff_of_pos_right n,
    le_div_iff₀ m, div_lt_iff₀ m]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith only [h,g]

variable (P : Finset Place) {M N : ℕ}

theorem exists_label (hm : 0 < M) (hn : 0 < N) (z : Point P) :
    ∃ x : Ground, Label P M N z x := by
  obtain ⟨x,hx,fin⟩ := finite_cover P hm z.2
  let u : Fin dimD → ℤ := fun i => ⌊((N:ℝ)*z.1 i-coordinates x i)/M⌋
  let y := (M:Ground) * algebraMap (𝓞 Ground) Ground (pack u)
  have by_v (v : Place) : valAt v y ≤ valAt v M := by
    unfold y
    rw [map_mul]
    exact mul_le_of_le_one_right ((valAt v).nonneg _) (norm_integer _ _)
  refine ⟨x+y,hx.add (fun v _ => (by_v v).trans (le_nat v M)), ?_, ?_⟩
  · intro i
    change 0 ≤ z.1 i - coordinates (x+y) i / N ∧
      z.1 i - coordinates (x+y) i / N < (M:ℝ)/N
    rw [coordinates_add,show coordinates y i = (M:ℝ) * u i by
      rw [show y = _ from rfl,coordinates_nat,coordinates_pack]]
    exact (interval hm hn _ _ _).mpr rfl
  · intro v
    change valAt v.val (z.2 v - (x+y)) ≤ _
    rw [←sub_sub]
    exact sub_cap _ (fin v) (by_v _)

theorem unique_label (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    {z : Point P} {x y : Ground} (hx : Label P M N z x) (hy : Label P M N z y) :
    x = y := by
  have diff (v : ↥P) : valAt v.val (x-y) ≤ valAt v.val M := by
    rw [show x-y = (z.2 v-y)-(z.2 v-x) by abel]
    exact sub_cap _ (hy.2.2 v) (hx.2.2 v)
  obtain ⟨c,hc⟩ := finite_unique P hm suit hx.1 hy.1 diff
  apply coordinates_inj
  funext i
  have hx' : 0 ≤ z.1 i - coordinates x i / N ∧
      z.1 i - coordinates x i / N < (M:ℝ)/N := hx.2.1 i
  have hy' : 0 ≤ z.1 i - coordinates y i / N ∧
      z.1 i - coordinates y i / N < (M:ℝ)/N := hy.2.1 i
  have e := congrArg (fun u => coordinates u i) hc
  change coordinates (x-y) i = coordinates ((M:Ground)*_) i at e
  rw [coordinates_sub, coordinates_nat, coordinates_integer] at e
  have coord : coordinates x i = coordinates y i + (M:ℝ)*zBasis.equivFun c i := by
    linarith only [e]
  rw [coord, interval hm hn] at hx'
  have eq0 : ⌊((N:ℝ)*z.1 i-coordinates y i)/M⌋ = 0 :=
    (interval hm hn (z.1 i) (coordinates y i) 0).mp (by simpa using hy')
  rw [coord,← hx',eq0,Int.cast_zero,mul_zero,add_zero]

theorem partition (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) (z : Point P) :
    ∃! x : Ground, Label P M N z x := by
  obtain ⟨x,hx⟩ := exists_label P hm hn z
  exact ⟨x,hx,fun _ hy => unique_label P hm hn suit hy hx⟩

def round (hm : 0 < M) (hn : 0 < N) (z : Point P) : Ground :=
  (exists_label P hm hn z).choose

theorem round_spec (hm : 0 < M) (hn : 0 < N) (z : Point P) :
    Label P M N z (round P hm hn z) :=
  (exists_label P hm hn z).choose_spec

theorem round_add (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) (z : Point P)
    {x : Ground} (hx : IntegralAway P x) :
    round P hm hn (z + map P N x) = round P hm hn z + x := by
  apply unique_label P hm hn suit (round_spec P hm hn _)
  refine ⟨(round_spec P hm hn z).1.add hx, ?_⟩
  rw [map_add, add_sub_add_right_eq_sub]
  exact (round_spec P hm hn z).2

/-- The partition as a product decomposition. -/
def partitionEquiv (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) :
    Point P ≃ {x // IntegralAway P x} × {z // Cell P M N z} where
  toFun z := (⟨round P hm hn z,(round_spec P hm hn z).1⟩,
    ⟨z - map P N (round P hm hn z),(round_spec P hm hn z).2⟩)
  invFun w := w.2.val + map P N w.1.val
  left_inv z := sub_add_cancel _ _
  right_inv w := by
    have e : round P hm hn (w.2.val + map P N w.1.val) = w.1.val :=
      unique_label P hm hn suit (round_spec P hm hn _) ⟨w.1.property,by
        rw [add_sub_cancel_right]; exact w.2.property⟩
    exact Prod.ext (Subtype.ext e) (Subtype.ext (by
      change w.2.val + map P N w.1.val - map P N (round P hm hn _) = _
      rw [e,add_sub_cancel_right]))

#print axioms partition
#print axioms round_add
#print axioms partitionEquiv
end ConcreteF.CRT.Lattice

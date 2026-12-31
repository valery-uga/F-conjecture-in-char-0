import ChartOps
import StarsOps
import TableExpanded
import LocalEightArrayLines

/-!
# Moving one vertex and fixing the opposite vertex

The coefficient point (s,b) represents s*t + b.  On the side through
x and y, a multiplier i acts by dilation of the slope coordinate about
the slope of z.  This file constructs all of the inverse probes, and
bounds the arithmetic depth of the sections and of the conjugated maps.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.Stars (factor factor_ne factor_inj factor_depth)
noncomputable section
namespace ConcreteF.MoveVertex

variable {k : Type*} [Field k] {N u d : ℕ} {w : k}
variable {x y z : k × k}

/-- Slope in the coefficient plane. The first coordinate is the
coefficient of t, the second is the constant term. -/
def slope (x y : k × k) := (y.2-x.2)/(y.1-x.1)

/-- Starting at x, replace its slope a by a_z+s(a-a_z). -/
def slide (x y z : k × k) (s : k) : k × k :=
  (x.1 + (s-1)*(x.1-z.1), x.2 + slope x y * ((s-1)*(x.1-z.1)))

def along (x y z : k × k) (s : k) : k :=
  (s-1)*(x.1-z.1)/(y.1-x.1)

@[simp] theorem slide_one (x y z : k × k) : slide x y z 1 = x := by simp [slide]

theorem slide_fst (hxz : x.1 ≠ z.1) {s : k} (hs : s ≠ 1) :
    (slide x y z s).1 ≠ x.1 := by
  intro he
  have hv : (s-1)*(x.1-z.1) = 0 := add_eq_left.mp he
  exact mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr hxz) hv

theorem slide_on (hxy : x.1 ≠ y.1) (z : k × k) (s : k) :
    sec (slide x y z s) =
      sec x + RatFunc.C (along x y z s) * (sec y - sec x) := by
  have ne : (RatFunc.C (y.1 - x.1) : RatFunc k) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr hxy.symm)
  rw [map_sub] at ne
  simp only [sec,lin,slide,slope,along,map_add,map_div₀,map_mul,map_sub,map_one]
  field_simp
  ring

def orbit (x y z : k × k) (i : Fin N) := slide x y z (factor k i)
def probe (x y z : k × k) (i j : Fin N) :=
  slide x y z (factor k j / factor k i)

/-- The original points are removed so every possible pair of
root-colored witnesses is usable in the subsequent two-ray test. -/
def side (x y z : k × k) (N : ℕ) : Finset (k × k) :=
  ((Finset.univ : Finset (Fin N × Fin N)).image
    (fun ij => probe x y z ij.1 ij.2)).erase x

def pairs (x y z : k × k) (N : ℕ) := side x y z N ×ˢ side x z y N

theorem side_card (x y z : k × k) (N : ℕ) : (side x y z N).card ≤ N^2 := by
  unfold side
  apply Finset.card_erase_le.trans
  apply Finset.card_image_le.trans
  simp [sq]

theorem pairs_card (x y z : k × k) (N : ℕ) : (pairs x y z N).card ≤ N^4 := by
  rw [pairs,Finset.card_product,show N^4 = N^2*N^2 by ring]
  exact Nat.mul_le_mul (side_card _ _ _ _) (side_card _ _ _ _)

theorem slope_depth (hx : Bdd w u x) (hy : Bdd w u y) :
    RatFunc.C (slope x y) ∈ opSet w (u+2) := by
  rw [slope,map_div₀,map_sub,map_sub]
  exact opSet_div (opSet_sub hy.2 hx.2) (opSet_sub hy.1 hx.1)

theorem slide_depth {s : k} (hx : Bdd w u x) (hy : Bdd w u y)
    (hz : Bdd w u z) (hs : RatFunc.C s ∈ opSet w d) :
    Bdd w (u+d+5) (slide x y z s) := by
  have a : RatFunc.C ((s-1)*(x.1-z.1)) ∈ opSet w (u+d+2) := by
    rw [map_mul,map_sub,map_sub,map_one]
    exact opSet_mul (opSet_mono w (by omega) (opSet_sub hs (opSet_one _ _)))
      (opSet_mono w (by omega) (opSet_sub hx.1 hz.1))
  constructor
  · rw [slide,map_add]
    exact opSet_add (opSet_mono _ (by omega) hx.1) (opSet_mono _ (by omega) a)
  · rw [slide,map_add,map_mul]
    refine opSet_add (opSet_mono _ (by omega) hx.2) (opSet_mul ?_ ?_)
    · exact opSet_mono _ (by omega) (slope_depth hx hy)
    · exact opSet_mono _ (by omega) a

theorem orbit_depth (hx : Bdd w u x) (hy : Bdd w u y)
    (hz : Bdd w u z) (i : Fin N) :
    Bdd w (u+N+5) (orbit x y z i) := slide_depth hx hy hz (factor_depth w i)

theorem probe_depth (hx : Bdd w u x) (hy : Bdd w u y)
    (hz : Bdd w u z) (i j : Fin N) :
    Bdd w (u+N+6) (probe x y z i j) := by
  apply slide_depth (d:=N+1) hx hy hz
  rw [map_div₀]
  exact opSet_div (factor_depth w j) (factor_depth w i)

theorem side_depth (hx : Bdd w u x) (hy : Bdd w u y)
    (hz : Bdd w u z) {r : k × k} (hr : r ∈ side x y z N) :
    Bdd w (u+N+6) r := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hr).2
  exact probe_depth hx hy hz i j

theorem side_on (hxy : x.1 ≠ y.1) {r : k × k} (hr : r ∈ side x y z N) :
    ∃ a : k, sec r = sec x + RatFunc.C a * (sec y - sec x) := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hr).2
  exact ⟨_,slide_on hxy _ _⟩

variable [CharZero k]

theorem probe_ne (hxz : x.1 ≠ z.1) {i j : Fin N} (h : i ≠ j) :
    (probe x y z i j).1 ≠ x.1 := by
  apply slide_fst hxz
  intro he
  exact h (factor_inj k (div_eq_one_iff_eq (factor_ne k i) |>.mp he).symm)

theorem probe_mem (hxz : x.1 ≠ z.1) (y : k × k) {i j : Fin N} (h : i ≠ j) :
    probe x y z i j ∈ side x y z N := by
  refine Finset.mem_erase.mpr ⟨fun e => probe_ne hxz h (congrArg Prod.fst e),?_⟩
  exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

theorem side_ne (hxz : x.1 ≠ z.1) {r : k × k} (hr : r ∈ side x y z N) :
    r.1 ≠ x.1 := by
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hr
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hm
  apply probe_ne hxz
  intro e
  change i = j at e
  subst j
  exact hne (by simp [probe, factor_ne k i])

/-- The motion in Note K §2. -/
def move (x y z : k × k) (i : Fin N) : Posn k :=
  motion (Units.mk0 (factor k i) (factor_ne k i))
    (slope x y * (factor k i-1)) 1
    (RatFunc.C ((1-factor k i)*z.1)*(RatFunc.X+RatFunc.C (slope x y)))

theorem move_slide (x y z : k × k) (i : Fin N) (s : k) :
    move x y z i (sec (slide x y z s)) =
    sec (slide x y z (factor k i*s)) := by
  simp only [move,motion_apply,Units.val_one,one_mul,sec,lin,slide,
    map_add,map_mul,sub_const,sub_var,Units.val_mk0,map_sub,map_one]
  ring

theorem move_orbit (x y z : k × k) (i : Fin N) :
    move x y z i (sec x) = sec (orbit x y z i) := by
  simpa only [slide_one,mul_one,orbit] using move_slide x y z i 1

theorem move_probe (x y z : k × k) (i j : Fin N) :
    move x y z i (sec (probe x y z i j)) = sec (orbit x y z j) := by
  rw [probe,move_slide,mul_div_cancel₀ _ (factor_ne k i)]
  rfl

theorem move_fix (x y z : k × k) (i : Fin N) :
    move x y z i (sec z) = sec z := by
  simp only [move,motion_apply,Units.val_one,one_mul,sec,lin,
    map_add,map_mul,sub_const,sub_var,Units.val_mk0,map_sub,map_one]
  ring

theorem move_small (hx : Bdd w u x) (hy : Bdd w u y)
    (hz : Bdd w u z) (i : Fin N) : small w (u+N+6) (move x y z i) := by
  have f := factor_depth w i
  have a := slope_depth hx hy
  unfold move
  apply small_motion
  · exact opSet_mono _ (by omega) f
  · rw [map_mul,map_sub,map_one]
    exact opSet_mul (opSet_mono _ (by omega) a)
      (opSet_mono _ (by omega) (opSet_sub f (opSet_one _ _)))
  · rw [Units.val_one]
    exact opSet_one _ _
  · rw [map_mul,map_sub,map_one]
    exact opSet_mul (opSet_mul
      (opSet_mono _ (by omega) (opSet_sub (opSet_one _ _) f)) (opSet_mono _ (by omega) hz.1))
      (opSet_add (opSet_X _ _) (opSet_mono _ (by omega) a))

def conjugate (g : Posn k) (x y z : k × k) (i : Fin N) : Posn k :=
  g * move x y z i * g⁻¹

theorem conjugate_small {g : Posn k} (hg : small w u g) (hx : Bdd w u x)
    (hy : Bdd w u y) (hz : Bdd w u z) (i : Fin N) :
    small w (4*u+N+22) (conjugate g x y z i) :=
  ((hg.mul (move_small hx hy hz i)).mul hg.inv).mono (by omega)

theorem conjugate_apply (g : Posn k) (x y z : k × k) (i : Fin N) (r : RatFunc k) :
    conjugate g x y z i (g r) = g (move x y z i r) := by
  simp [conjugate]

#print axioms side_on
#print axioms side_depth
#print axioms pairs_card
#print axioms move_probe
#print axioms conjugate_small

end ConcreteF.MoveVertex

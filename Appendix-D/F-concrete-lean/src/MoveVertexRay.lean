import MoveVertexSecond

/-!
# Canonical coordinates for the two nonhorizontal rays

Here 0, X and X−1 are the canonical positions of the center and the
two unit-amplitude marks. The map to a given pair leaves the relative
slopes of linear marks unchanged. The hypotheses allow the two outer
anchors to have equal slopes.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.MoveVertex

variable {k : Type*} [Field k] {x y z a : k × k} {N n r b : ℕ} {w : k}
    {m : Posn k}

def ray (i a : k) := RatFunc.C a * (RatFunc.X - RatFunc.C i)

def amp (x y : k × k) := y.1 - x.1

def gap (x y z : k × k) := slope x y - slope x z

def chartPoint (x y z : k × k) (i a : k) : k × k :=
  (x.1+a, x.2+a*(slope x y-gap x y z*i))

structure Oblique (x y z : k × k) : Prop where
  xy : x.1 ≠ y.1
  xz : x.1 ≠ z.1
  off : SecondChart.det x y z ≠ 0

theorem Oblique.flip (h : Oblique x y z) : Oblique x z y := by
  refine ⟨h.xz,h.xy,?_⟩
  rw [show SecondChart.det x z y = -SecondChart.det x y z by unfold SecondChart.det; ring]
  exact neg_ne_zero.mpr h.off

theorem Oblique.gap_ne (h : Oblique x y z) : gap x y z ≠ 0 := by
  intro en
  apply h.off
  have e := sub_eq_zero.mp en
  have hy := sub_ne_zero.mpr h.xy.symm
  have hz := sub_ne_zero.mpr h.xz.symm
  unfold slope at e
  have eq := (div_eq_div_iff hy hz).mp e
  unfold SecondChart.det
  linear_combination -eq

def Oblique.canonical (h : Oblique x y z) : Posn k :=
  motion (Units.mk0 (gap x y z)⁻¹ (inv_ne_zero h.gap_ne))
    (slope x y / gap x y z)
    (Units.mk0 (RatFunc.C (gap x y z)) ((map_ne_zero _).mpr h.gap_ne)) (sec x)

theorem Oblique.canonical_apply (h : Oblique x y z) (i a : k) :
    h.canonical (ray i a) = sec (chartPoint x y z i a) := by
  have ne : (RatFunc.C (gap x y z) : RatFunc k) ≠ 0 :=
    (map_ne_zero _).mpr h.gap_ne
  simp only [canonical,motion_apply,Units.val_mk0,ray,sec,chartPoint,lin,
    map_mul,map_add,map_sub,map_div₀,map_inv₀,sub_const,sub_var]
  field_simp
  ring

theorem Oblique.canonical_zero (h : Oblique x y z) : h.canonical 0 = sec x := by
  simp only [canonical,motion_apply,map_zero,mul_zero,add_zero]

theorem chartPoint_xy (xy : x.1 ≠ y.1) (z : k × k) :
    chartPoint x y z 0 (amp x y) = y := by
  simp only [chartPoint,amp,slope,mul_zero,sub_zero,add_sub_cancel,
    mul_div_cancel₀ _ (sub_ne_zero.mpr xy.symm)]

theorem chartPoint_xz (xz : x.1 ≠ z.1) (y : k × k) :
    chartPoint x y z 1 (amp x z) = z := by
  simp only [chartPoint,amp,gap,slope,mul_one,sub_sub_cancel,add_sub_cancel,
    mul_div_cancel₀ _ (sub_ne_zero.mpr xz.symm)]

theorem chartPoint_side (ha : a ∈ side x y z N) :
    chartPoint x y z 0 (amp x a) = a := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
  simp only [chartPoint,amp,probe,slide,mul_zero,sub_zero,add_sub_cancel_left]
  exact Prod.ext rfl (by simp only [mul_comm _ (slope x y)])

theorem chartPoint_other (ha : a ∈ side x z y N) :
    chartPoint x y z 1 (amp x a) = a := by
  have eq : chartPoint x y z 1 (amp x a) = chartPoint x z y 0 (amp x a) := by
    simp only [chartPoint,gap,mul_zero,mul_one,sub_zero,sub_sub_cancel]
  exact eq.trans (chartPoint_side ha)

theorem Oblique.canonical_y (h : Oblique x y z) :
    h.canonical (ray 0 (amp x y)) = sec y := by
  rw [h.canonical_apply, chartPoint_xy h.xy]

theorem Oblique.canonical_z (h : Oblique x y z) :
    h.canonical (ray 1 (amp x z)) = sec z := by
  rw [h.canonical_apply, chartPoint_xz h.xz]

theorem Oblique.canonical_pair (h : Oblique x y z) {q : (k × k) × (k × k)}
    (hq : q ∈ usable x y z N) :
    h.canonical (ray 0 (amp x q.1)) = sec q.1 ∧
    h.canonical (ray 1 (amp x q.2)) = sec q.2 := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp hq
  rw [h.canonical_apply,h.canonical_apply,
    chartPoint_side (Finset.mem_erase.mp a).2,chartPoint_other (Finset.mem_erase.mp b).2]
  exact ⟨rfl,rfl⟩

/-- Nonzero and distinct readings on each ray, in the order C,A,D,A. -/
structure Amplitudes (a b c d : k) : Prop where
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  nd : d ≠ 0
  ab : a ≠ b
  cd : c ≠ d

theorem Oblique.amplitudes [CharZero k] (h : Oblique x y z)
    {q : (k × k) × (k × k)} (hq : q ∈ usable x y z N) :
    Amplitudes (amp x y) (amp x q.1) (amp x z) (amp x q.2) := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp hq
  obtain ⟨ay,ma⟩ := Finset.mem_erase.mp a
  obtain ⟨bz,mb⟩ := Finset.mem_erase.mp b
  refine ⟨sub_ne_zero.mpr h.xy.symm,sub_ne_zero.mpr (side_ne h.xz ma),
    sub_ne_zero.mpr h.xz.symm,sub_ne_zero.mpr (side_ne h.xy mb),?_,?_⟩
  · intro e
    apply ay
    have eq := congrArg (chartPoint x y z 0) e
    rw [chartPoint_xy h.xy,chartPoint_side ma] at eq
    exact eq.symm
  · intro e
    apply bz
    have eq := congrArg (chartPoint x y z 1) e
    rw [chartPoint_xz h.xz,chartPoint_other mb] at eq
    exact eq.symm

theorem chartPoint_ne (x y z : k × k) (i : k) {a : k} (ha : a ≠ 0) :
    chartPoint x y z i a ≠ x := by
  intro e
  exact ha (add_eq_left.mp (congrArg Prod.fst e))

theorem amp_small (hx : Bdd w n x) (hy : Bdd w n y) : RatFunc.C (amp x y) ∈ opSet w (n+1) := by
  rw [amp,map_sub]; exact opSet_sub hy.1 hx.1

theorem gap_small (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    RatFunc.C (gap x y z) ∈ opSet w (n+3) := by
  rw [gap,map_sub]
  exact opSet_sub (slope_depth hx hy) (slope_depth hx hz)

theorem Oblique.canonical_small (h : Oblique x y z)
    (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    small w (n+4) h.canonical := by
  have a := gap_small hx hy hz
  unfold canonical
  apply small_motion
  · rw [Units.val_mk0,map_inv₀]; exact opSet_inv a
  · rw [map_div₀]
    exact opSet_div (opSet_mono _ (by omega) (slope_depth hx hy)) a
  · rw [Units.val_mk0]
    exact opSet_mono _ (by omega) a
  · exact opSet_mono _ (by omega) hx.sec_mem

theorem Oblique.comp_small (h : Oblique x y z)
    (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    (hm : small w n m) : small w (2*n+8) (m*h.canonical) :=
  (hm.mul (h.canonical_small hx hy hz)).mono (by omega)

theorem chartPoint_small (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    {i a : k} (hi : RatFunc.C i ∈ opSet w b) (ha : RatFunc.C a ∈ opSet w b)
    (le : n+3 ≤ b) : Bdd w (b+4) (chartPoint x y z i a) := by
  constructor
  · rw [chartPoint,map_add]
    exact opSet_add (opSet_mono _ (by omega) hx.1) (opSet_mono _ (by omega) ha)
  · rw [chartPoint,map_add,map_mul,map_sub,map_mul]
    exact opSet_add (opSet_mono _ (by omega) hx.2) (opSet_mul (opSet_mono _ (by omega) ha)
      (opSet_sub (opSet_mono _ (by omega) (slope_depth hx hy))
        (opSet_mul (opSet_mono _ le (gap_small hx hy hz)) hi)))

theorem pair_amplitudes_small (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    {q : (k × k) × (k × k)} (hq : q ∈ usable x y z N) (hb : n+N+7 ≤ b) :
    RatFunc.C (amp x y) ∈ opSet w b ∧ RatFunc.C (amp x q.1) ∈ opSet w b ∧
    RatFunc.C (amp x z) ∈ opSet w b ∧ RatFunc.C (amp x q.2) ∈ opSet w b := by
  obtain ⟨a,a'⟩ := pair_depth hx hy hz hq
  exact ⟨opSet_mono _ (by omega) (amp_small hx hy),
    opSet_mono _ hb (amp_small (hx.mono (by omega)) a),
    opSet_mono _ (by omega) (amp_small hx hz),
    opSet_mono _ hb (amp_small (hx.mono (by omega)) a')⟩

theorem chartPoint_read (h : Oblique x y z)
    (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) {i a : k}
    (hi : RatFunc.C i ∈ opSet w b) (ha : RatFunc.C a ∈ opSet w b)
    (ne : a ≠ 0) (le : n+3 ≤ b) (g : Posn k) :
    ∃ t, Bdd w (b+4) t ∧ t ≠ x ∧
      (g*h.canonical) (ray i a) = g (sec t) :=
  ⟨_,chartPoint_small hx hy hz hi ha le,chartPoint_ne x y z i ne,
    congrArg g (h.canonical_apply i a)⟩

#print axioms Oblique.canonical_apply
#print axioms Oblique.amplitudes
#print axioms Oblique.comp_small
#print axioms chartPoint_read
end ConcreteF.MoveVertex

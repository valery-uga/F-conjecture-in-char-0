import StarsGeometryData
import StarsExclusion

/-!
# From the transverse-star estimate to the heavy profile argument

The transformation is exact on the finite rows because the density on a
row multiplies its original mass by the square of the given witness.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Stars
noncomputable section
namespace ConcreteF.Row

universe u
variable {k : Type u} {H J : Type*} [Field k] [CharZero k]
variable {w : k} {a b d : ℕ} {α : ℝ} {r₀ : RatFunc k}

omit [CharZero k] in
theorem density_mass (T : Table k) (U : Finset (Posn k)) (f : T.Point → ℝ)
    (P : T.Rows U → Prop) :
    mass (density T U f) P = wgt (T.W U) (fun i => flag (P i) * f (row T U i)^2) := by
  unfold density mass wgt
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem stars_profile (T : Table k) (U : Finset (Posn k)) (o v h : RatFunc k)
    (r : H → k) (p : Paint) (W : J → Witness H k) (i j l : J)
    (inj : Function.Injective r) (iv : ∀ c : k, v ≠ RatFunc.C c*h)
    (ij : (W i).r ≠ (W j).r) (il : (W i).r ≠ (W l).r)
    (paint : ∃ q : Paint, q.val (W i).c = 1 ∧ q.val (W j).c = 2 ∧ q.val (W l).c = 3)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a) (nr : r₀ ≠ 0)
    (vf : v ∈ sectionPlane 0 r₀) (hf : h ∈ sectionPlane 0 r₀)
    (ho : o ∈ opSet w b) (hv : v ∈ opSet w b) (hh : h ∈ opSet w b)
    (hr : ∀ u, RatFunc.C (r u) ∈ opSet w b)
    (ht : ∀ u, RatFunc.C (W u).t ∈ opSet w b)
    (ha : α ∈ Set.Ioc (0:ℝ) 1) (room : b+Sc.N α+a+9 ≤ d)
    (rows : ∀ x ∈ starRows (r (W i).r) (r (W j).r) (r (W l).r) (Sc.N α), ∃ t, r t = x)
    (f : T.Point → ℝ) (bound : ∀ t, f t ^ 2 ≤ 1)
    (lo : α ≤ mass (density T U f) (Seen (color T U o v h r p) W)) :
    ∃ (Y : Type u) (_ : Fintype Y) (S : Y → Spot H k),
      (∀ m, (Finset.univ.filter fun y => (S y).r = m).card ≤ 2) ∧
      (∀ y, RatFunc.C (S y).t ∈ opSet w (b+Sc.N α+3)) ∧
      ThickRows T U o v h r p W S α f := by
  let P := probes o v h r W i j l (Sc.N α)
  let X := color T U o v h r p
  let V := vertex o v h r W
  obtain ⟨S,eq,dep⟩ := chooseSpots o v h r W i j l ht rows
  refine ⟨↥P,inferInstance,S,spots_fiber o v h r W i j l inj iv ij il S eq,dep,?_⟩
  obtain ⟨q,h1,h2,h3⟩ := paint
  have mem (m : J) : V m ∈ opSet w (b+3) :=
    basePoint_mem ho hv hh (hr _) (ht _)
  have frame (m : J) : V m ∈ sectionPlane o r₀ :=
    base_in_frame o vf hf _ _
  have named (u : T.Rows U) (ev : Seen X W u) (m : J) :
      (overpaint p q).val (T.χ U u (V m)) = q.val (W m).c := congrArg q.val (ev m)
  rw [density_mass] at lo
  have many := T.stars_abundant test size hU (mem i) (mem j) (mem l)
    nr (frame i) (frame j) (frame l) (Sc.m_pos ha) (Sc.n_pos ha) (by omega) (overpaint p q)
    (Seen X W) (fun u => f (row T U u)) (fun u e =>
      ⟨(named u e i).trans h1, (named u e j).trans h2, (named u e l).trans h3⟩)
    (fun u _ => bound _) ha.1 (Sc.cap ha) lo
  unfold ThickRows
  rw [density_mass]
  refine many.trans (wgt_mono (T.W_nn U) ?_)
  intro u
  exact mul_le_mul_of_nonneg_right (flag_mono
    (fun e => ⟨e.1, crowded_of_probes T U o v h r p q S eq u e.2⟩)) (sq_nonneg _)

#print axioms stars_profile
end ConcreteF.Row

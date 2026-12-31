import MoveVertexRay
import DoubleCover

/-!
# The regularity input reduced to the two canonical axes

This implication leaves a single analytic assertion about 0, the two
axes of indices 0 and 1, and the tested nonzero rays. It keeps the
full chart in the action rather than changing the row measure.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.MoveVertex (ray amp Amplitudes Oblique repeats tolerance usable)
noncomputable section
namespace ConcreteF.Windows.Two
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {T : Table Ground} {m : Posn Ground}
    {u r b n v : ℕ} {x y z : Ground × Ground}

/-- The five specified colors in the normalized coordinates. -/
def anchored (a b c d : Ground) (χ : RatFunc Ground → Fin 4) : Prop :=
  χ 0 = 1 ∧ χ (ray 0 a) = 2 ∧ χ (ray 0 b) = 0 ∧
    χ (ray 1 c) = 3 ∧ χ (ray 1 d) = 0

/-- Every simple expression giving a tested ray is allowed. A zero
amplitude merely gives the center again, so is omitted. -/
def noReturn (n : ℕ) (χ : RatFunc Ground → Fin 4) : Prop :=
  ∀ i a : Ground, RatFunc.C i ∈ opSet omegaK n →
    RatFunc.C a ∈ opSet omegaK n → a ≠ 0 → χ (ray i a) ≠ 1

def inChart (T : Table Ground) (m : Posn Ground) (p : Paint)
    (s : T.Active) : RatFunc Ground → Fin 4 :=
  p.val ∘ T.colors s ∘ m

def canonicalEvent (n : ℕ) (a b c d : Ground) (χ : RatFunc Ground → Fin 4) :=
  anchored a b c d χ ∧ noReturn n χ

/-- The remaining two-ray estimate has no quantification over the
vertices of the original triangle. Both the axis and amplitude of
every nonzero reading are explicit scalar expressions. -/
def CanonicalInput (T : Table Ground) (bound n r : ℕ) : Prop :=
  ∀ (g : Posn Ground), small omegaK bound g → ∀ (p : Paint) (a b c d : Ground),
    Amplitudes a b c d →
    RatFunc.C a ∈ opSet omegaK bound → RatFunc.C b ∈ opSet omegaK bound →
    RatFunc.C c ∈ opSet omegaK bound → RatFunc.C d ∈ opSet omegaK bound →
    mass T.wt (fun s => canonicalEvent n a b c d (inChart T g p s)) ≤ tolerance r

theorem noReturn_mono {χ : RatFunc Ground → Fin 4}
    (h : noReturn n χ) (le : b ≤ n) : noReturn b χ :=
  fun i a hi ha => h i a (opSet_mono _ le hi) (opSet_mono _ le ha)

theorem CanonicalInput.adjust (h : CanonicalInput T b n r)
    (hin : u ≤ b) (hout : n ≤ v) : CanonicalInput T u v r := by
  intro g hg p a b' c d hA ha hb hc hd
  apply le_trans _ (h g (hg.mono hin) p a b' c d hA
    (opSet_mono _ hin ha) (opSet_mono _ hin hb)
    (opSet_mono _ hin hc) (opSet_mono _ hin hd))
  exact mass_mono T.wt_nn fun _ e => ⟨e.1,noReturn_mono e.2 hout⟩

theorem ray_mem (h : Oblique x y z)
    (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (room : u+3 ≤ n) (late : n+4 ≤ v)
    (m : Posn Ground) {i a : Ground}
    (hi : RatFunc.C i ∈ opSet omegaK n) (ha : RatFunc.C a ∈ opSet omegaK n) (ne : a ≠ 0) :
    ∃ t ∈ points v, t ≠ x ∧ (m*h.canonical) (ray i a) = m (sec t) := by
  obtain ⟨t,ht,hne,eq⟩ := MoveVertex.chartPoint_read h hx hy hz hi ha ne room m
  exact ⟨t,(mem_points t).mpr (ht.mono late),hne,eq⟩

/-- All positions after the move are still read in the original table. -/
theorem ray_depth (h : Oblique x y z)
    (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (room : u+3 ≤ n) (hm : small omegaK u m) {i a : Ground}
    (hi : RatFunc.C i ∈ opSet omegaK n) (ha : RatFunc.C a ∈ opSet omegaK n) :
    (m*h.canonical) (ray i a) ∈ opSet omegaK (u+n+10) := by
  rw [Equiv.Perm.mul_apply,h.canonical_apply]
  exact opSet_mono _ (by omega)
    (hm.act (MoveVertex.chartPoint_small hx hy hz hi ha room).sec_mem)

theorem in_canonical (h : Oblique x y z)
    (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (room : u+3 ≤ n) (late : n+4 ≤ v)
    (p : Paint) {q : (Ground × Ground) × (Ground × Ground)}
    (hq : q ∈ usable x y z (repeats r)) (s : T.Active)
    (e : MoveVertex.twoRayEvent x y z m (p.val.symm 1) (p.val.symm 2) (p.val.symm 3)
      (fun _ => points v) q (T.colors s)) :
    canonicalEvent n (amp x y) (amp x q.1) (amp x z) (amp x q.2)
      (inChart T (m*h.canonical) p s) := by
  obtain ⟨⟨cx,cy,cz⟩,ca,cb,noneB⟩ := e
  obtain ⟨ha,hb⟩ := h.canonical_pair hq
  constructor
  · simp only [anchored,inChart,Function.comp_apply,Equiv.Perm.mul_apply,
      h.canonical_zero,h.canonical_y,h.canonical_z,ha,hb,cx,cy,cz,ca,cb,
      p.property,Equiv.apply_symm_apply,and_self]
  intro i a hi ha' na eq
  obtain ⟨t,ht,hne,et⟩ := ray_mem h hx hy hz room late m hi ha' na
  apply noneB t ht hne
  change p.val (T.colors s ((m*h.canonical) (ray i a))) = 1 at eq
  rw [et] at eq
  exact p.val.eq_symm_apply.mpr eq

theorem from_canonical (hm : small omegaK u m) (hu : u ≤ r)
    (room : r+3 ≤ n) (late : n+4 ≤ v)
    (rays : CanonicalInput T (4*r+repeats r+22) n r) :
    RayInput T m u r v := by
  intro p X Y Z hxy hxz hdet q hq
  have hx := ((mem_points _).mp X.property).mono hu
  have hy := ((mem_points _).mp Y.property).mono hu
  have hz := ((mem_points _).mp Z.property).mono hu
  let h : Oblique X.val Y.val Z.val := ⟨hxy,hxz,hdet⟩
  obtain ⟨a,b,c,d⟩ := MoveVertex.pair_amplitudes_small (b:=4*r+repeats r+22)
    hx hy hz hq (by omega)
  have goal := rays (m*h.canonical)
    ((h.comp_small hx hy hz (hm.mono hu)).mono (by omega)) p
    (amp X.val Y.val) (amp X.val q.1) (amp X.val Z.val) (amp X.val q.2)
    (h.amplitudes hq) a b c d
  refine le_trans ?_ goal
  apply mass_mono T.wt_nn
  intro s e
  exact in_canonical h hx hy hz room late p hq s e

#print axioms ray_mem
#print axioms ray_depth
#print axioms in_canonical
#print axioms from_canonical
end ConcreteF.Windows.Two

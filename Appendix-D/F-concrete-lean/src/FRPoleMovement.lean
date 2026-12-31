import FRPoleStage

/-!
# Deriving all digit-shift color tests from ordinary congruence movement

The required pairs are integral, sufficiently shallow and congruent at the
chosen period depth. Their first elements are the anchors 0,1,t. Thus no
independent hypothesis of control for the whole list of pole digits is
required when a bounded-pair estimate has already been proved.
-/

open scoped Classical NumberField
open NumberField RationalSections RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.Final.PoleData
noncomputable section
namespace ConcreteF

namespace CRT
variable {k : Type*} [Field k] [NumberField k] {I : Type*} [Fintype I]
    {P : PrimeOf k} {m n b : ℕ} [NeZero m]
    {L : QuotientLift (𝓞 k) k (R P m)}
    {w : k} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4} {e : ℝ}

theorem CongruenceLaw.same_reduction (h : CongruenceLaw P m w n wt χ e)
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
    {x y : Pt k} {p : Pt (R P m)} (sx : shortPt w n x) (sy : shortPt w n y)
    (hx : L.ReducesPt x p) (hy : L.ReducesPt y p) :
    mass wt (fun i => χ i (lin x.1 x.2) ≠ χ i (lin y.1 y.2)) ≤ e :=
  h x y sx sy ⟨reduces_bounded he hr hx.1, reduces_bounded he hr hx.2⟩
    ⟨reduces_bounded he hr hy.1, reduces_bounded he hr hy.2⟩
    ⟨reduces_close he hr hx.1 hy.1, reduces_close he hr hx.2 hy.2⟩

/-- A displacement along the line z--t. -/
def rayPoint (z : Bool) (r : k) : Pt k := (r,(1-r)*endpoint k z)

omit [NumberField k] in
theorem rayPoint_label (z : Bool) (r : k) :
    lin (rayPoint z r).1 (rayPoint z r).2 = Table.poleRay z r := by
  simp only [rayPoint,lin,Table.poleRay,map_mul,map_sub,map_one]
  ring

omit [NeZero m] in
theorem rayPoint_reduces {r : k} {v : R P m} (z : Bool) (h : L.Reduces r v) :
    L.ReducesPt (rayPoint z r) (v,(1-v)*endpoint (R P m) z) :=
  ⟨h,(L.reduces_one.sub h).mul (endpoint_reduces L z)⟩

omit [NumberField k] in
theorem rayPoint_short {r : k} (z : Bool) (h : RatFunc.C r ∈ opSet w b)
    (le : b+2 ≤ n) : shortPt w n (rayPoint z r) := by
  refine ⟨opSet_mono w (by omega) h,?_⟩
  simp only [rayPoint,map_mul,map_sub,map_one]
  exact opSet_mono w le (opSet_mul (opSet_sub (opSet_one _ _) h) (endpoint_mem _ _ _))

theorem CongruenceLaw.anchor (h : CongruenceLaw P m w n wt χ e)
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
    (z a : Bool) {s : k} (hs : L.Reduces s 0)
    (short : RatFunc.C s ∈ opSet w b) (le : b+3 ≤ n) :
    mass wt (fun i => χ i (Table.poleRay z (endpoint k a + s)) ≠
      χ i (Table.poleRay z (endpoint k a))) ≤ e := by
  have q := endpoint_reduces L a
  have q' := q.add hs
  rw [add_zero] at q'
  have m1 := endpoint_mem w b a
  have m2 : RatFunc.C (endpoint k a+s) ∈ opSet w (b+1) := by
    rw [map_add]
    exact opSet_add m1 short
  rw [← rayPoint_label,← rayPoint_label z (endpoint k a)]
  exact h.same_reduction he hr (rayPoint_short z m2 le)
    (rayPoint_short z m1 (by omega)) (rayPoint_reduces z q') (rayPoint_reduces z q)

end CRT

namespace Scales
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {T : Table Ground} {Q : Scales} {n : ℕ} {ξ : Q.V → Ground}
    {U : Q.V → T.Active → Prop} {e : Q.V → ℝ}

theorem pole_shift_from_congruence (room : Q.PoleRoom n)
    (off : JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ)
    (move : ∀ v, CRT.CongruenceLaw (Q.place v) (Q.n v) omegaK n
      (Q.assigned T U v) T.colors (e v))
    (total : (∑ v, e v) ≤ (1/(2:ℝ)^24)/8) (p : Paint) :
    T.ShiftControl (jointPeriods Q.G Q.L Q.G' Q.L' zetaO) ξ
      (T.namedPositive (Q.assigned T U) p) (2^24) := by
  have cost : (∑ v, e v) ≤ (1/((2^24 : ℕ):ℝ))/8 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using total
  refine ⟨fun _ => e,fun _ => e,fun _ => cost,fun _ => cost,?_,?_⟩
  · intro z v a
    have s := shift_bounded (Q.for_period_base v) Q.for_period_constants Q.for_period_pole
      (off v) a
    have le : shiftDepth Q.periodDepth (Q.R' v) Q.Constants Q.PoleArguments + 3 ≤ n :=
      (Nat.add_le_add_left (by decide : 3 ≤ 11) _).trans (room.depth v)
    have x := (move v).anchor (L := Q.L' v) rfl rfl z false
      ((off v).choose_spec.2.2.2.2 a) s le
    change mass (cut T.wt (U v)) (fun i => T.colors i (Table.poleRay z (0+_)) ≠
      T.colors i (Table.poleRay z 0)) ≤ _ at x
    rw [mass_cut,zero_add,show Table.poleRay z 0 = RatFunc.C (endpoint Ground z) by
      simp [Table.poleRay]] at x
    exact (mass_mono T.wt_nn (fun i h => ⟨of_cut_pos h.1.1,h.2⟩)).trans x
  intro z v a
  have s := shift_bounded (Q.for_period_base v) Q.for_period_constants Q.for_period_pole
    (off v) a
  have le : shiftDepth Q.periodDepth (Q.R' v) Q.Constants Q.PoleArguments + 3 ≤ n :=
    (Nat.add_le_add_left (by decide : 3 ≤ 11) _).trans (room.depth v)
  have x := (move v).anchor (L := Q.L' v) rfl rfl z true
    ((off v).choose_spec.2.2.2.2 a) s le
  change mass (cut T.wt (U v)) (fun i => T.colors i (Table.poleRay z (1+_)) ≠
    T.colors i (Table.poleRay z 1)) ≤ _ at x
  rw [mass_cut,show Table.poleRay z 1 = (RatFunc.X : RatFunc Ground) by
    simp [Table.poleRay]] at x
  exact (mass_mono T.wt_nn (fun i h => ⟨of_cut_pos h.1.1,h.2⟩)).trans x

#print axioms pole_shift_from_congruence
end Scales
end ConcreteF

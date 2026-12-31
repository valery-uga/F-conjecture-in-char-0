import RayCountWork
import RayPattern
import RayInitialEntry
import RayInitialParams

/-!
# One common scalar stage suffices for the two-ray contradiction

The prefix and word tests are supplied by the Bundle. The input scalar
comparisons are imposed only on the event E₀₁ of the larger array.
-/
open scoped Classical BigOperators
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.RayInitial
open ConcreteF.RayStage (delta error At Short movers mem_movers)
open ConcreteF.RayLaw (Law)
open ConcreteF.RayMatrix (Sizes)
open ConcreteF.RayPattern (Bundle Cheap)
open ConcreteF.Windows (jump jump_order)
noncomputable section
namespace ConcreteF.RayCount
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {T : Table Ground} {H R Q : Law Ground} {p : Paint}
    {q : ℝ} {u n s a b : ℕ} {x x' z z' : Ground}

def AllControls (T : Table Ground) (H R Q : Law Ground) (p : Paint)
    (n s b u : ℕ) : Prop :=
  ∀ L : Law Ground, L.support ⊆ movers (jump 14 n) →
    rowControl T H R Q L p b (movers (s+6)) 0 1 0 2 (delta u) ∧
    rowControl T H R Q L p b (movers (s+6)) 0 1 1 3 (delta u)

theorem reciprocals (B : Bundle u n q R) {c i : Ground}
    (cc : c=0 ∨ c=1) (hi : i ∈ RayPattern.indices (indices B.V) c) (nz : i ≠ 0) :
    (recip B.Y nz).support ⊆ movers (jump 14 n) := by
  intro x hx
  have small := (B.ismall cc hi).rise (jump_order (by decide : 8 ≤ 12) n)
  have dep : jump 12 n + 4 ≤ jump 14 n :=
    RayPattern.pay_four ((show 100 ≤ 256 by decide).trans (B.hu.trans B.hb)) (by decide)
  refine mem_movers.mpr ⟨(recip B.Y nz).nz x hx,?_⟩
  obtain ⟨y,hy,rfl⟩ := (B.Y.map_mem _ _).mp hx
  exact (small.div (B.ysmall _ hy)).rise (by omega)

theorem thirdTests (B : Bundle u n q R) (ctrl : AllControls T H R Q p n s b u) :
    ThirdTests T H R Q B.Y B.Z p B.V (movers (s+6)) b (u:ℝ)⁻¹ (delta u) (delta u ^ 2) := by
  have sz := Sizes.inverse ((show 8 ≤ 256 by decide).trans B.hu)
  have sub : B.Z.support ⊆ movers (jump 14 n) :=
    fun x h => mem_movers.mpr ⟨B.Z.nz _ h,(B.zsmall _ h).rise (jump_order (by decide) n)⟩
  exact ⟨sz.pos,sz.mean_cost,tiny sz.pos sz.small,B.ym,B.zm,
    fun _ hi nz => (ctrl _ (reciprocals B (.inr rfl) hi nz)).1,
    fun _ hi nz => (ctrl _ (reciprocals B (.inl rfl) hi nz)).2,
    (ctrl _ sub).1,(ctrl _ sub).2⟩

theorem sampleChecks (B : Bundle u n q R)
    (room : s+10+(s+10)+8+a+4 ≤ b) (ctrl : AllControls T H R Q p n s b u) :
    Checks T a H R Q B.T B.Z p (movers (s+6)) 0 2 (u^20) (delta u) ∧
    Checks T a H R Q B.T B.Z p (movers (s+6)) 1 3 (u^20) (delta u) := by
  have one : (1 : Ground) ∈ movers (jump 14 n) :=
    mem_movers.mpr ⟨one_ne_zero,RayPattern.cheap_one _ _⟩
  have xs (i) (hi : i < u^20) : (B.T (i+1)).support ⊆ movers (jump 14 n) :=
    fun _ h => mem_movers.mpr ⟨(B.T _).nz _ h,
      (B.tsmall i hi _ h).rise (jump_order (by decide) n)⟩
  have zs : B.Z.support ⊆ movers (jump 14 n) :=
    fun _ h => mem_movers.mpr ⟨B.Z.nz _ h,(B.zsmall _ h).rise (jump_order (by decide) n)⟩
  have z0 := RayPattern.cheap_zero omegaK (s+8)
  have z1 := RayPattern.cheap_one omegaK (s+8)
  constructor
  · exact Averages.of_controls (fun L h => control_first T H R Q L p z0 z1 room
      zero_ne_one (ctrl _ h).1) one xs zs
  · exact Averages.of_controls (fun L h => control_second T H R Q L p z0 z1 room
      zero_ne_one (ctrl _ h).2) one xs zs

theorem parameter_eq (B : Bundle u n q R) :
    0 < q ∧ q ≤ 1 ∧ 76*(u:ℝ)⁻¹ ≤ q ∧ (u:ℝ)*q = 256 := by
  have lo := B.hu
  have big : (256:ℝ) ≤ (u:ℝ) := by exact_mod_cast lo
  have ux : (0:ℝ) < (u:ℝ) := by linarith
  have h : q = 256*(u:ℝ)⁻¹ := by linarith only [B.hq]
  rw [h]
  have inv := inv_anti₀ (by norm_num : (0:ℝ)<256) big
  have ip : (0:ℝ) < (u:ℝ)⁻¹ := by positivity
  refine ⟨by positivity, by linarith only [inv],by linarith only [ip],?_⟩
  field_simp

/-- The full per-level argument. The depth b is the larger array B₂,
and a is B₁. The two embeddings, the two applications of the direction
estimate, and both exceptional estimates are derived in this theorem. -/
theorem combined (B : Bundle u n q R)
    (hs : Short H s) (hn : jump 12 n ≤ s) (ha : s+14 ≤ a)
    (hb : 2*(s+10)+12+a ≤ b)
    (early : T.tests omegaK a) (small : (T.expand omegaK a).card ≤ 2*T.core.card)
    (late : T.tests omegaK b) (large : (T.expand omegaK b).card ≤ 2*T.core.card)
    (anchors : Anchors H R Q (error u) x x' z z')
    (inc : admitted (indices B.V) (movers (s+6)) H x z)
    (ctrl : AllControls T H R Q p n s b u) :
    mass (weight T a H) (Loaded T a H p (indices B.V) (movers (s+6)) x x' z z') < q := by
  let A := movers (s+6)
  let W' := W T a H R Q B.T B.Z p (indices B.V) A x x' z z' (u^20) (delta u) (u:ℝ)⁻¹
  have bound : s+10+(s+10)+8+a+4 ≤ b := by omega
  have dirs : ∀ y ∈ B.V, RatFunc.C y ∈ opSet omegaK (s+6) :=
    fun _ hy => (B.vsmall _ hy).rise (by omega)
  have amp : ∀ y ∈ A, RatFunc.C y ∈ opSet omegaK (s+6) :=
    fun _ hy => (mem_movers.mp hy).2
  have incl : ∀ y : Ground, y ≠ 0 → Cheap omegaK (s+6) y → y ∈ A :=
    fun _ ne d => mem_movers.mpr ⟨ne,d⟩
  obtain ⟨first,last⟩ := sampleChecks B bound ctrl
  have count : 2 ≤ B.V.card := by have := B.hu; have := B.hb; have := B.card; omega
  have ax := endpoints count
  have lo := (show 8 ≤ 256 by decide).trans B.hu
  obtain ⟨qp,qu,margin,eq⟩ := parameter_eq B
  obtain ⟨bu,gap⟩ := margins qp qu eq
  rw [B.hq] at gap
  have f := B.few_table T p false W' hs hn ha early (.inl rfl) ax.1 incl
    first_good first_flat
  have r := B.few_table T (reversedPaint p) true W' hs hn ha early (.inr rfl) ax.2 incl
    second_good second_flat
  exact after_few late large early small dirs amp (by omega) bound inc
    (Losses.inverse lo) anchors first last
    (enough (Sizes.inverse lo) margin) count qp.le (by positivity)
    (by omega : 0 < u) bu gap (thirdTests B ctrl) r f

#print axioms thirdTests
#print axioms sampleChecks
#print axioms combined
end ConcreteF.RayCount

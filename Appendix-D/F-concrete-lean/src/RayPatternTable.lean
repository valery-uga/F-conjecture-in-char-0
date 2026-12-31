import RayPatternIndices
import RayCountTable
import RayMatrixParams
import WordRays

/-!
# The joint direction estimate on each expanded row

The only analytical input in this statement is the one-ray flatness (3).
The proof selects the opposite pairs by RayMatrix.one_ray and obtains a
combinatorial line from the common numerical word bound.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
open ConcreteF.RayInitial (Rows read clearOn)
open RationalSections.Compactness (Paint)
noncomputable section
namespace ConcreteF.RayPattern
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {u n t d j l s a : ℕ} {q ε : ℝ}
    {H R Y Z G : Law Ground} {T : ℕ → Law Ground} {V Xi A : Finset Ground}
    {c : Ground}

theorem phi_cheap {i r r' z : Ground} (hi : Cheap omegaK s i)
    (hr : Cheap omegaK s r) (hr' : Cheap omegaK s r') (hz : Cheap omegaK s z) :
    Cheap omegaK (s+5) (phi i r r' z) := by
  have m := (hr'.sub hr).mul (hz.rise (Nat.le_succ _))
  have b := (hr'.rise (by omega : s ≤ s+2)).sub m
  exact ((hi.rise (by omega : s ≤ s+3)).mul b).div
    ((hr.mul hr').rise (by omega))

theorem clear_of_bounds {x : Ground} {col : RatFunc Ground → Fin 4}
    {D : Finset Ground} {pairs : Finset (Ground×Ground)}
    (cD : c ∈ D) (xc : Cheap omegaK s x) (xn : x ≠ 0)
    (scal : ∀ i ∈ indices D c, Cheap omegaK s i)
    (xsmall : ∀ r ∈ Xi, Cheap omegaK s r)
    (zsmall : ∀ z ∈ Z.support, Cheap omegaK s z)
    (pairs0 : ∀ e ∈ pairs, e.1 ≠ 0 ∧ e.2 ≠ 0)
    (psmall : ∀ e ∈ pairs, Cheap omegaK s e.1 ∧ Cheap omegaK s e.2)
    (incl : ∀ y : Ground, y ≠ 0 → Cheap omegaK (s+6) y → y ∈ A)
    (center : col 0 = 1) (clear : clearOn D A col) :
    Clear col x c Z pairs (indices D c) Xi := by
  refine ⟨center,?_,?_⟩
  · intro e he
    have f (z : Ground) (nz : z ≠ 0) (ch : Cheap omegaK s z) :
        col (point x c z) ≠ 1 :=
      clear _ cD _ (incl _ (mul_ne_zero xn nz) ((xc.mul ch).rise (by omega)))
    exact ⟨f _ (pairs0 e he).1 (psmall e he).1,
           f _ (pairs0 e he).2 (psmall e he).2⟩
  intro i hi _ r hr r' hr' _ z hz nz
  have a := phi_cheap (scal _ hi) (xsmall _ hr) (xsmall _ hr') (zsmall _ hz)
  exact clear _ (index_spec hi).2 _
    (incl _ (mul_ne_zero xn nz) ((xc.rise (by omega : s ≤ s+5)).mul a))

theorem few_table (U : Table Ground) (p : Paint) (rev : Bool) (W : Rows U a G → Prop)
    (hu : 256 ≤ u) (hq : q/256 = (u:ℝ)⁻¹) (hn : Windows.jump 2 u ≤ n)
    (ep : (l:ℝ)⁻¹ ≤ ε) (es : ε < (u:ℝ)⁻¹)
    (pre : Prefix omegaK t T H R (((u:ℝ)⁻¹)^10) (recordCount (4*u^20)) (u^20))
    (sample : Sampler omegaK t d n V Y Xi (q^2/2^24) ε)
    (xs : ∀ r ∈ Xi, r ≠ 0 ∧ Cheap omegaK j r)
    (level : d+4 ≤ j) (depth : j+4 ≤ l)
    (affine : AffineAt omegaK l Z)
    (late : ExplicitCurve.E (ExplicitCurve.E l) ≤ s)
    (amps : ∀ h ∈ G.support, Cheap omegaK s h)
    (room : s+14 ≤ a) (law : U.tests omegaK a)
    (cc : c = 0 ∨ c = 1) (cm : c ∈ RayCount.indices V)
    (incl : ∀ y : Ground, y ≠ 0 → Cheap omegaK (s+6) y → y ∈ A)
    (good : ∀ i, W i → 0 < U.weights i.1.2 ∧ read U a G p i 0 = 1 ∧
        clearOn (RayCount.indices V) A (read U a G p i))
    (flat : ∀ i, W i → OnRay (read U a G p i) i.2.val c T R Z
       (u^20) (u:ℝ)⁻¹ (((u:ℝ)⁻¹)^10)) :
    RayCount.Few rev V
      (fun i => Eligible (read U a G p i) i.2.val c Y Z (u:ℝ)⁻¹
        (indices (RayCount.indices V) c)) W (q^2/2^24) := by
  have td := sample.rise
  have ls : l ≤ s :=
    (ExplicitCurve.E.grows _).trans ((ExplicitCurve.E.grows _).trans late)
  have le : 0 ≤ ε := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans ep
  have hp : 0 < q := by linarith
  have cs (m : ℕ) : Cheap omegaK m c := by
    rcases cc with rfl | rfl
    · exact cheap_zero _ _
    · exact cheap_one _ _
  have ismall (i) (hi : i ∈ indices (RayCount.indices V) c) : Cheap omegaK j i := by
    have q₀ (m) (hm : m ∈ RayCount.indices V) : Cheap omegaK (d+2) m :=
      RayCount.idx_depth sample.vsmall m hm
    exact (index_depth q₀ (cs _) hi).rise level
  refine few_of_flat (w := omegaK) (S := opSet omegaK a) (d := s+9)
    rev (read U a G p) (fun i => i.2.val) c W le es (by positivity)
    (Sizes.inverse (show 8 ≤ u by omega)) (pre.tests (by omega) affine)
    (fun _ h => mem_pairSet.mpr h) pre.pairs sample
    (ray_lines hu hq hn _) ?_ flat
  intro i wi E sub
  obtain ⟨pos,center,clear⟩ := good i wi
  have h₁ := G.nz _ i.2.property
  have h₂ := amps _ i.2.property
  have built := prepare pre affine ep (by omega) depth late h₁ h₂ (cs j) ismall xs
  have ok := clear_of_bounds cm h₂ h₁
    (fun v hv => (ismall _ hv).rise (by omega))
    (fun v hv => (xs _ hv).2.rise (by omega)) built.zsmall
    (pairs := pairSet T H (u^20))
    (fun e he => by
      obtain ⟨⟨m,_,hm⟩,_,hy⟩ := mem_pairSet.mp he
      exact ⟨(T (m+1)).nz _ hm,hy⟩)
    built.psmall incl center clear
  exact built.apply (law i.1.1.val i.1.1.property) U.nn
    (opSet_mono omegaK room) p pos ok sub

#print axioms phi_cheap
#print axioms clear_of_bounds
#print axioms few_table
end ConcreteF.RayPattern

import ObliqueFreqRay

/-!
# Color frequencies at affine samples on the oblique axis

A single law on the field can be used for every affine bijection
with coefficients in the specified arithmetic ball. The summand at
a sample equal to the fixed endpoint is zero.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.TwoCenter
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ObliqueFreq

set_option maxHeartbeats 1050000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {n d D N : ℕ}
    {h a b : Ground} {p : Paint} {s : Groundˣ} {L : RayLaw.Law Ground}

theorem half_value (hm : small omegaK n m) (hh : h = 0 ∨ h = 1)
    (limit : 4*n+40 ≤ D) (room : n+4 ≤ N)
    (ds : C s.val ∈ opSet omegaK n) {w : Ground} (hs : s.val = ratio h w)
    {i : T.Active} (event : names T m N h p i)
    (hit : p.val (T.colors i (m (C w*X))) = 2) :
    atCore T (shift T (m*dilation (C h*X) s) (half T D n h p)) i = 1/2 := by
  let g := m*dilation (C h*X) s
  let t := T.act g⁻¹ (row T T.core i)
  change 1/2 * Star.window T (T.expand omegaK D) (C h*X) (marks h n) p t = 1/2
  have read (R) :
      (p.val ∘ T.read t) R = p.val (T.colors i (m (dilation (C h*X) s R))) := by
    unfold t
    rw [Function.comp_apply,T.read_pull]
    rfl
  have sg : small omegaK D g⁻¹ :=
    (hm.mul (dilation_small (line_depth hh _) ds)).inv.mono (by omega)
  have ok : t.1 ∈ T.expand omegaK D :=
    Finset.mem_image₂.mpr ⟨_,mem_pool.mpr sg,_,i.1.property,rfl⟩
  obtain ⟨center,third,alone⟩ := event
  suffices eq : Star.window T (T.expand omegaK D) (C h*X) (marks h n) p t = 1 by
    rw [eq,mul_one]
  apply flag_true
  refine ⟨ok,?_,⟨C (1-h)*X,Finset.mem_insert_self ..,?_⟩,
    ⟨dilation (C h*X) s⁻¹ 1,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (mult_at.mpr ds)),?_⟩,?_⟩
  · rw [read,dilation_apply,sub_self,mul_zero,add_zero,center]
  · rw [read,ratio_target hh w hs,hit]
  · rw [read,←Equiv.Perm.mul_apply (dilation (C h*X) s) (dilation (C h*X) s⁻¹),
      ←dilation_mul,mul_inv_cancel,dilation_one,Equiv.Perm.one_apply,third]
  intro R hR eq
  rw [read] at eq
  rcases Finset.mem_insert.mp hR with rfl|hR
  · rw [ratio_target hh w hs,hit] at eq
    exact ((by decide : (2:Fin 4) ≠ 1) eq).elim
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hR
  change p.val (T.colors i (m (dilation (C h*X) s (dilation (C h*X) r⁻¹ 1)))) = 1 at eq
  rw [←Equiv.Perm.mul_apply (dilation (C h*X) s) (dilation (C h*X) r⁻¹),←dilation_mul] at eq
  obtain ⟨mem,off⟩ := negative hh ds (mult_at.mp hr) room
  exact (alone _ mem off eq).elim

theorem ratio_depth (big : 100 ≤ d) (hh : h = 0 ∨ h = 1)
    (da : C a ∈ opSet omegaK d) (db : C b ∈ opSet omegaK d)
    {l : Ground} (dl : C l ∈ opSet omegaK (E (E (P d)))) :
    C (ratio h (a*l+b)) ∈ opSet omegaK (jump 3 d) := by
  have cost : E (E (P d)) ≤ jump 2 d := Price.budget (Price.budget (P_le_jump 0 _))
  have hd := (jump 2).grows d
  have room := RayStage.prep big (by decide : 2 < 3)
  rw [ratio,map_div₀,map_sub,map_add,map_mul,map_sub,map_sub,map_one]
  apply opSet_mono _ (by omega : jump 2 d+4 ≤ jump 3 d)
  exact opSet_div (opSet_sub (opSet_add (opSet_mul (opSet_mono _ hd da)
    (opSet_mono _ cost dl)) (opSet_mono _ (by omega) db)) (scalar_depth hh _))
    (opSet_sub (opSet_sub (opSet_one _ _) (scalar_depth hh _)) (scalar_depth hh _))

theorem witness (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (hm : small omegaK d m) (test : T.tests omegaK D)
    (size : (T.expand omegaK D).card ≤ 2*T.core.card) (p : Paint)
    (hh : h = 0 ∨ h = 1) (ha : a ≠ 0)
    (da : C a ∈ opSet omegaK d) (db : C b ∈ opSet omegaK d)
    (dep : ∀ l ∈ L.support, C l ∈ opSet omegaK (E (E (P d))))
    (aff : ∀ r t : Ground, r ≠ 0 → C r ∈ opSet omegaK (P d) → C t ∈ opSet omegaK (P d) →
      ∀ f : Ground → ℝ, (∀ x, |f x| ≤ 1) →
      |L.avg (fun l => f (r*l+t)) - L.avg f| ≤ (P d:ℝ)⁻¹) :
    ∃ f : T.Point → ℝ, UnitVector T f ∧
      (∀ r : Groundˣ, C r.val ∈ opSet omegaK d →
        rootNorm T (shift T (dilation (m (C h*X)) r) f-f) ≤ (d:ℝ)⁻¹) ∧
      ∀ i, names T m (jump 10 d) h p i →
        1/2 * L.avg (fun l => flag (p.val (T.colors i (m (C (a*l+b)*X))) = 2)) ≤
          atCore T f i := by
  let n := jump 3 d
  have grow : d ≤ n := (jump 3).grows _
  have lim : 4*n+40 ≤ jump 10 d := (RayStage.fit (big.trans grow)).trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide : 3 < 10)))
  have lim' := lim.trans room
  let v := half T D n h p
  let F := fun l => term T m v h (ratio h (a*l+b))
  have hv : UnitVector T v := half_unit hh (by omega) test size p
  have unit (l) : UnitVector T (F l) := term_unit hv _ _ _
  refine ⟨mean T L F,mean_unit unit,?_,?_⟩
  · intro r hr
    have cost := RayStage.fit big
    have d0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
    apply le_trans _ (inv_anti₀ d0 (Nat.cast_le.mpr (P.grows d)))
    apply mean_drift unit (A := fun l => r.val*l+offset h a b r.val) _ (by positivity)
      (aff r.val _ r.ne_zero (opSet_mono _ (P.grows d) hr)
        (opSet_mono _ (by omega) (offset_mem hh da db hr)))
    intro l
    unfold F
    rw [term_shift hm,ratio_move ha]
  intro i event
  rw [←L.mul_avg]
  change _ ≤ L.avg (fun l => atCore T (F l) i)
  apply L.avg_mono
  intro l hl
  by_cases hit : p.val (T.colors i (m (C (a*l+b)*X))) = 2
  · have ne : a*l+b ≠ h := by
      intro e
      rw [e,event.1] at hit
      exact (by decide : (1:Fin 4) ≠ 2) hit
    have nz : ratio h (a*l+b) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr ne) (by rcases hh with rfl|rfl <;> simp)
    rw [flag_true hit,mul_one]
    unfold F term
    rw [dif_pos nz]
    exact (half_value (hm.mono grow) hh lim' (by omega)
      (s := Units.mk0 _ nz) (ratio_depth big hh da db (dep l hl)) rfl event hit).ge
  rw [flag_false hit,mul_zero]
  exact (unit l).nn _

#print axioms witness
end ConcreteF.ObliqueFreq

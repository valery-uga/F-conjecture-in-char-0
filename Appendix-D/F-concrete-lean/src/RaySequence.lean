import RayOuter

/-!
# Constructing the scalar levels in order

One fresh quotient law at each step supplies every required change
of amplitude at that step. Only after the final quotient is constructed
do we choose the common averaging law H.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.Windows
open ConcreteF.RayLaw (Law)
open ConcreteF.RayInitial (Moves)
noncomputable section
namespace ConcreteF.RayStage
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

def baseSize (u i : ℕ) := run 20 (jump 5 u) i
def outer (u : ℕ) := jump 24 u

theorem base_ge (u i : ℕ) : u ≤ baseSize u i :=
  ((jump 5).grows _).trans (run_grows 20 _ _)

theorem base_step (u i : ℕ) : baseSize u (i+1) = jump 20 (baseSize u i) := rfl

theorem base_mono (u : ℕ) : Monotone (baseSize u) :=
  monotone_nat_of_le_succ (fun i => (jump 20).grows (baseSize u i))

variable {u i : ℕ}
theorem count_ok (hu : 256 ≤ u) : u^80 ≤ ExplicitCurve.count (jump 5 u) :=
  (Row.Sc.pow_le_P (show 100 ≤ u by omega) (by decide)).trans
    ((P_le_jump 5 _).trans ((Nat.le_succ _).trans (ExplicitCurve.count_ge _)))

theorem base_end (hu : 256 ≤ u) : baseSize u (u^80) ≤ jump 22 u :=
  (jump_budget 20 _ (count_ok hu)).trans
    (jump_comp (by decide : 21 < 22) (by decide : 5 < 22))

theorem later (hu : 256 ≤ u) (hi : i < u^80) :
    jump 17 (baseSize u i) + 1 ≤ jump 16 (baseSize u (u^80)) := by
  have big := hu.trans (base_ge u i)
  have a := prep (show 100 ≤ baseSize u i by omega) (by decide : 17 < 20)
  have l : baseSize u (i+1) ≤ baseSize u (u^80) :=
    base_mono u (Nat.succ_le_of_lt hi)
  exact ((Nat.add_le_add (le_refl _) (by decide : 1 ≤ 9)).trans a).trans
    ((base_step u i).symm.le.trans (l.trans ((jump 16).grows _)))

theorem last_room (hu : 256 ≤ u) : jump 17 (baseSize u (u^80)) ≤ outer u :=
  ((jump 17).mono (base_end hu)).trans
    (jump_comp (by decide : 17 < 24) (by decide : 22 < 24))

theorem level_room (hu : 256 ≤ u) (hi : i < u^80) :
    jump 14 (baseSize u i) ≤ outer u :=
  (jump_le (by decide : 14 ≤ 17) (base_mono u hi.le)).trans (last_room hu)

theorem outer_large (u : ℕ) : u ≤ outer u := (jump 24).grows _

structure Sequence (u : ℕ) where
  H : Law Ground
  R : ℕ → Law Ground
  final : Short H (outer u)
  initial : ∀ i, Short (R i) (baseSize u i)
  decrease : ∀ i < u^80, Dissipates H (R i) (R (i+1))
    (movers (jump 14 (baseSize u i))) (error u)
  anchors : ∀ i < u^80, ∀ x, At u x → x ≠ 0 → Moves H (R i) (R (i+1)) (error u) x

private def chain (S : ℕ → Law Ground) (G : Law Ground) : ℕ → Law Ground
  | 0 => G.map (fun _ => 1) (fun _ _ => one_ne_zero)
  | i+1 => (S i).quotient (S i)

theorem make (hu : 256 ≤ u) : Nonempty (Sequence u) := by
  choose S dep quot legal using fun i : ℕ => chosen hu (base_ge u i)
  let G := S (u^80)
  let R := chain S G
  have init (i : ℕ) : Short (R i) (baseSize u i) := by
    cases i with
    | zero =>
      intro z hz
      obtain ⟨a,_,rfl⟩ := (G.map_mem (fun _ => 1) (fun _ _ => one_ne_zero)).mp hz
      exact RayPattern.cheap_one _ _
    | succ i => exact (quot i).mono (jump_order (by decide : 17 ≤ 20) _)
  refine ⟨⟨G,R,(dep _).mono (last_room hu),init,?_,?_⟩⟩
  · intro i hi w hw f hf
    have big := hu.trans (base_ge u i)
    have nn : 0 ≤ error u := by rw [error_eq]; positivity
    have l := valid_step (show 100 ≤ baseSize u i by omega) (later hu hi)
      (init i) (dep i) (legal i) (legal (u^80)) nn w hw
    exact RayInitial.drop hf l
  intro i hi z hz nz
  have big := hu.trans (base_ge u i)
  exact movements (show 100 ≤ baseSize u i by omega) (later hu hi) (init i)
    (legal i) (legal (u^80)) (hz.rise (base_ge _ _)) nz

theorem pay_error (hu : 256 ≤ u) :
    4*((u^80:ℕ):ℝ)⁻¹ + 40*error u ≤ 5*delta u^8 := by
  have p := WordEst.inv_pos_of (show 100 ≤ u by omega)
  have s : (u:ℝ)⁻¹ ≤ 1/8 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 8 ≤ u by omega))
  have r : delta u ≤ 1/8 := (pow_le_pow_left₀ p.le s 10).trans (by norm_num)
  exact charges (pow_pos p _) r (by rw [Nat.cast_pow,delta,←pow_mul,inv_pow])

#print axioms last_room
#print axioms make
#print axioms pay_error
end ConcreteF.RayStage

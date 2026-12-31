import RayStage
import RayInitialEnergy
import RayPatternDepth
import RayLaw

/-!
# Multiplicative laws for a common scalar level

A whole ball of bounded scalar expressions replaces the finite list
of operations at a level. All subsequent choices of its support are
permitted. Thus the chain can be made before any event is inspected.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.Windows ConcreteF.SecondChart
open ConcreteF.RayLaw (Law)
open ConcreteF.RayInitial (Step Moves)
open ConcreteF.RayPattern (Cheap)
open ConcreteF.RayMatrix (Scale)
noncomputable section
namespace ConcreteF.RayStage
set_option maxHeartbeats 930000
set_option maxRecDepth 3600
variable {u b t d : ℕ} {H R S : Law Ground} {ω : ℝ}

def At (n : ℕ) (x : Ground) := Cheap omegaK n x
def Short (L : Law Ground) (n : ℕ) := ∀ x ∈ L.support, At n x
def movers (n : ℕ) := (Windows.scalars n).erase 0
theorem mem_movers {n : ℕ} {x : Ground} : x ∈ movers n ↔ x ≠ 0 ∧ At n x := by
  rw [movers,Finset.mem_erase,Windows.scalars,Finset.mem_preimage]
  rfl

theorem Short.mono (a : Short S t) (le : t ≤ b) : Short S b :=
  fun x h => opSet_mono _ le (a x h)

theorem At.rise {z : Ground} (a : At t z) (le : t ≤ b) : At b z :=
  opSet_mono _ le a

theorem At.inv {z : Ground} (a : At t z) : At (t+1) z⁻¹ := by
  unfold At Cheap
  rw [map_inv₀]
  exact opSet_inv a

def delta (u : ℕ) := ((u:ℝ)⁻¹)^10
def error (u : ℕ) := delta u ^ 12

theorem error_eq (u : ℕ) : error u = ((u^120:ℕ):ℝ)⁻¹ := by
  rw [error,delta,←pow_mul,Nat.cast_pow,inv_pow]

def Stable (S : Law Ground) (ω : ℝ) (b : ℕ) :=
  ∀ z : Ground, z ≠ 0 → At b z → Scale S ω z

theorem stable_at (hu : 256 ≤ u) (ub : u^120 ≤ b) :
    ∃ S, Short S (RayLaw.height b) ∧ Stable S (error u) b := by
  have low := (hu.trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)).trans ub
  obtain ⟨S,size,small⟩ := Law.multiplicative omegaK (show 100 ≤ b by omega)
  have k : (0:ℝ) < (u^120:ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
  have y : (↑(u^120:ℕ) : ℝ) ≤ 2*b := by exact_mod_cast (show u^120 ≤ 2*b by omega)
  refine ⟨S,size,fun z nz short f h => ?_⟩
  rw [error_eq]
  exact (small z nz short f h).trans (inv_anti₀ k y)

theorem chosen (hu : 256 ≤ u) (ub : u ≤ b) :
    ∃ S, Short S (jump 17 b) ∧ Short (S.quotient S) (jump 17 b) ∧ Stable S (error u) (jump 16 b) := by
  have big := hu.trans ub
  have power : u^120 ≤ jump 16 b :=
    (Row.Sc.pow_le_P (show 100 ≤ u by omega) (by decide)).trans
      ((P.mono ub).trans (P_le_jump _ _))
  obtain ⟨L,d,s⟩ := stable_at hu power
  have h : RayLaw.height (jump 16 b)+1 ≤ jump 17 b := by
    have z := big.trans ((jump 16).grows b)
    have le := RayLaw.room (show 100 ≤ jump 16 b by omega)
    exact (Nat.add_le_add (P.grows _) (by decide : 1 ≤ 3)).trans
      (le.trans ((E_le_jump 16 _).trans (jump_twice 16 _)))
  exact ⟨L,d.mono ((Nat.le_succ _).trans h),
    Short.mono (S:=L.quotient L) (t := RayLaw.height (jump 16 b)+1)
      (L.quotient_depth L d d) h,s⟩

theorem prep (h : 100 ≤ b) {i j : ℕ} (ij : i < j) : jump i b+9 ≤ jump j b := by
  have a := h.trans ((jump i).grows b)
  exact (plus_nine a).trans ((P_le_jump i _).trans (jump_comp ij ij))

theorem valid_step {t' : ℕ} (large : 100 ≤ b) (last : jump 17 b+1 ≤ t')
    (sizeR : Short R b) (sizeS : Short S (jump 17 b))
    (ss : Stable S ω (jump 16 b)) (sh : Stable H ω t') (no : 0 ≤ ω)
    (w : Ground) (hw : w ∈ movers (jump 14 b)) :
    Step H R (S.quotient S) S ω w := by
  obtain ⟨nw,dw⟩ := mem_movers.mp hw
  have wid := prep large (by decide : 14 < 16)
  have le : jump 16 b ≤ t' :=
    (jump_order (by decide) b).trans ((Nat.le_succ _).trans last)
  refine ⟨rfl,no,nw,sh _ nw (dw.rise (by omega)),?_,?_⟩
  · intro r hr
    have dn := sizeS r hr
    have rn := S.nz _ hr
    exact ⟨sh _ rn (dn.rise (by omega)),sh _ (inv_ne_zero rn) (dn.inv.rise last)⟩
  intro r hr
  have h : At (jump 14 b) r := (sizeR r hr).rise ((jump 14).grows _)
  have small : At (jump 16 b) (r*w)⁻¹ :=
    (At.inv (t:=jump 14 b+1) (z:=r*w) (Cheap.mul h dw)).rise (by omega)
  have nz := inv_ne_zero (mul_ne_zero (R.nz _ hr) nw)
  exact ⟨sh _ nz (small.rise le), (ss _ nz small).quotient _⟩

theorem movements {t' : ℕ} (large : 100 ≤ b) (last : jump 17 b+1 ≤ t')
    (sizeR : Short R b)
    (ss : Stable S ω (jump 16 b)) (sh : Stable H ω t')
    {a : Ground} (small : At b a) (nz : a ≠ 0) :
    Moves H R (S.quotient S) ω a := by
  intro r hr
  have room := prep large (by decide : 0 < 16)
  have rb := (jump 0).grows b
  have q : At (jump 16 b) (r/a) := At.rise (t:=b+1) (Cheap.div (sizeR r hr) small) (by omega)
  have ll := jump_order (by decide : 16 ≤ 17) b
  have n := div_ne_zero (R.nz _ hr) nz
  exact ⟨sh _ n (q.rise (by omega)), (ss _ n q).quotient _⟩

#print axioms stable_at
#print axioms chosen
#print axioms valid_step
#print axioms movements
end ConcreteF.RayStage

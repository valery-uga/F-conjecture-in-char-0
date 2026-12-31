import FRMomEnergyPair

/-!
# The horizontal triangle on the main core

Both energies are computed by summing over the original, untruncated
group orbits. The expansion is used only to justify the list bounds.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A] {q : A → ℝ} {w : k} {d e : ℕ}

theorem horizontal_lower (T : Table k)
    (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64) (x : A → k) (inj : Function.Injective x)
    (hx : ∀ a, RatFunc.C (x a) ∈ opSet w e) (lim : e+3 ≤ d)
    {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (W : T.Active → Prop) (named : Named T W 0 1 RatFunc.X) (hw : α ≤ mass T.wt W) :
    2*(α^3/2^16) ≤ pairEnergy T q x 0 0 (indicator T W) +
      pairEnergy T q x (-1) 1 (indicator T W) := by
  let U := T.expand w d
  let X (a : A) := RatFunc.C (x a)
  let F (a b : A) := pairVec T (x a) (x b) (indicator T W)
  let Z (i : T.Rows U) (a b : A) := F a b (row T U i)
  have mem (a : A) : member w d (X a) :=
    memberC (opSet_mono w (by omega) (hx a))
  have line (a : A) : runs 0 1 (X a) := ⟨x a,by simp [X]⟩
  have hF (a b : A) : ∀ i, i.1 ∉ U → F a b i = 0 :=
    pairVec_support T W (hx a) (hx b) lim
  have lo := weighted_lower_two (T.W U) (T.W_nn U) pq
    (tableRead T w d X) (tableRead T w d X) (fun i => T.χ U i RatFunc.X) Z
    (fun i _ a b => pairVec_nn T _ _ _ _)
    (fun i _ a b => pairVec_active T named (x a) (x b) (row T U i))
    ha ha1
    (fun a b => triangle_cap T h size (mem a) (mem b) (memberX _ _))
    (fun a b => two_cap T h size mem mem (memberX _ _) line line a b)
    ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 63/64)).trans
      (pairVec_total T pq atom x inj hx lim W))
  obtain ⟨p,t⟩ := pairVec_energy T q x (indicator T W)
  rw [← p, ← t, ← axis2_weight T q U F hF, ← axis2_weight T q U
    (fun j i => F i j) (fun j i => hF i j)]
  rw [add_comm]
  exact lo

def pairM (k : Type*) [Field k] : Fin 2 → k := ![0,-1]
def pairC (k : Type*) [Field k] : Fin 2 → k := ![0,1]

theorem horizontal_weighted (T : Table k)
    (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64) (x : A → k) (inj : Function.Injective x)
    (hx : ∀ a, RatFunc.C (x a) ∈ opSet w e) (lim : e+3 ≤ d)
    {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (W : T.Active → Prop) (named : Named T W 0 1 RatFunc.X) (hw : α ≤ mass T.wt W) :
    α^3/2^16 ≤ wgt (fun _ : Fin 2 => (1:ℝ)/2)
      (fun i => rowEnergy T q x (pairM k i) (pairC k i) 1 0 (indicator T W)) := by
  have low := horizontal_lower T h size pq atom x inj hx lim ha ha1 W named hw
  rw [wgt, Fin.sum_univ_two]
  simp only [pairM,pairC,Matrix.cons_val_zero,Matrix.cons_val_one,← pairEnergy_eq T pq]
  linarith only [low]

#print axioms horizontal_lower
#print axioms horizontal_weighted
end ConcreteF.TriEnergy

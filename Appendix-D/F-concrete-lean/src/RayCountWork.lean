import RayCountExceptions
import RayInitialRich
import RayPatternTable

/-! The two orientations of the excellent-row hypotheses and their common count. -/
open scoped Classical BigOperators
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.RayInitial
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayLaw (Law)
open ConcreteF.RayPattern (OnRay)
noncomputable section
namespace ConcreteF.RayCount

variable {T : Table Ground} {H R Q Y Z : Law Ground} {p : Paint} {X : ℕ → Law Ground}
    {V A : Finset Ground} {η δ ε κ q ω : ℝ} {a b e L : ℕ} {x x' z z' : Ground}
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def reversedPaint (p : Paint) : Paint :=
  ⟨p.val.trans swap,by change swap (p.val 0) = 0; rw [p.property]; decide⟩

theorem swap_one : swap 1 = 1 := by decide

theorem swap_active (c : Fin 4) : swap c = 2 ↔ c = 3 := by
  have s : swap 3 = 2 := by decide
  exact ⟨fun e => swap.injective (e.trans s.symm),fun h => h.symm ▸ s⟩

theorem first_flat (j : Rows T a H)
    (e : W T a H R Q X Z p (indices V) A x x' z z' L δ η j) :
    OnRay (read T a H p j) j.2.val 0 X R Z L η δ := by
  have h := e.2.2.1
  exact ⟨_,h.1.1,h.1.2,h.2⟩

theorem second_flat (j : Rows T a H)
    (e : W T a H R Q X Z p (indices V) A x x' z z' L δ η j) :
    OnRay (read T a H (reversedPaint p) j) j.2.val 1 X R Z L η δ := by
  have h := e.2.2.2
  have eq : RayPattern.f (read T a H (reversedPaint p) j) j.2.val 1 =
      (fun s => along T a p 1 3 j.1 (j.2.val*s)) := by
    funext s
    apply congrArg flag
    exact propext (swap_active _)
  unfold OnRay
  rw [eq]
  exact ⟨_,h.1.1,h.1.2,h.2⟩

theorem first_good (j : Rows T a H)
    (e : W T a H R Q X Z p (indices V) A x x' z z' L δ η j) :
    0 < T.weights j.1.2 ∧ read T a H p j 0 = 1 ∧
        clearOn (indices V) A (read T a H p j) :=
  ⟨e.1,e.2.1.1.1,e.2.1.2⟩

theorem second_good (j : Rows T a H)
    (e : W T a H R Q X Z p (indices V) A x x' z z' L δ η j) :
    0 < T.weights j.1.2 ∧ read T a H (reversedPaint p) j 0 = 1 ∧
        clearOn (indices V) A (read T a H (reversedPaint p) j) := by
  obtain ⟨pos,c,n⟩ := first_good j e
  refine ⟨pos,(congrArg swap c).trans swap_one,?_⟩
  intro d hd s hs h
  exact n d hd s hs (swap.injective (h.trans swap_one.symm))

theorem after_few
    (late : T.tests omegaK b)
    (large : (T.expand omegaK b).card ≤ 2*T.core.card)
    (early : T.tests omegaK a)
    (small : (T.expand omegaK a).card ≤ 2*T.core.card)
    (dirs : ∀ y ∈ V, RatFunc.C y ∈ opSet omegaK e)
    (amp : ∀ y ∈ A, RatFunc.C y ∈ opSet omegaK e)
    (aroom : e+2 ≤ a) (room : e+4+(e+4)+8+a+4 ≤ b)
    (inc : admitted (indices V) A H x z)
    (budget : Losses η δ ω L) (anchors : Anchors H R Q ω x x' z z')
    (first : Checks T a H R Q X Z p A 0 2 L δ)
    (last : Checks T a H R Q X Z p A 1 3 L δ)
    (enough : 36*η+2*δ ≤ q/2)
    {M : ℕ} (hN : 2 ≤ V.card) (hq : 0 ≤ q) (hp : 0 ≤ κ)
    (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q)
    (gap : 2*δ+4*κ < q/(8*(M:ℝ)))
    (tests : ThirdTests T H R Q Y Z p V A b η δ ε)
    (fc : Few true V (eligibleC T H Y Z p V a η)
       (W T a H R Q X Z p (indices V) A x x' z z' L δ η) κ)
    (fd : Few false V (eligibleD T H Y Z p V a η)
       (W T a H R Q X Z p (indices V) A x x' z z' L δ η) κ) :
    mass (weight T a H) (Loaded T a H p (indices V) A x x' z z') < q := by
  by_contra! start
  have retained := (ten early small amp aroom inc budget anchors first last start enough).1
  exact finish T H Q p late large early small dirs amp aroom (by omega) _
    (enter inc) hN hq tests.dp.le hp mp mb gap retained fc fd
    (tests.left dirs room) (tests.right dirs room)

#print axioms first_flat
#print axioms second_flat
#print axioms after_few
end ConcreteF.RayCount

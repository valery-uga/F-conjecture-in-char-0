import SignedCutExternal

/-!
# Cost of the adaptive dilation tests

At stage j the width depends on the answers through j−1. An incoming
bound y pays for computing that width by E(y). The continuation costs
at most K(E(y)) and the next stage costs at most E(K(E(y))). Final
packing and the extra arithmetic of both disjoint-window lists fit the
same H₀ budget.
-/
open scoped Classical BigOperators
open ConcreteF.CRT ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy.Signed

def stageSize (K : Size) (x j : ℕ) := repeatFn (sandwich K).eval j x
def offerLimit (K : Size) (x j : ℕ) := E (stageSize K x j)

variable {K : Size} {x a m N j : ℕ} {h : ℕ → ℕ}

theorem stage_ge (K : Size) (x j : ℕ) : x ≤ stageSize K x j :=
  repeat_size_grows (sandwich K) _ _

theorem stage_incr (K : Size) (x : ℕ) {i j : ℕ} (h : i ≤ j) :
    stageSize K x i ≤ stageSize K x j :=
  repeat_size _ _ (srefl _) h (Nat.le_refl _)

theorem charge_offer (K : Size) (x j : ℕ) :
    E (K (offerLimit K x j)) = stageSize K x (j+1) := rfl

theorem charge_next (K : Size) (x j : ℕ) :
    E (stageSize K x j) ≤ stageSize K x (j+1) :=
  (K.grows _).trans (E.grows _)

/-- The continuation's answer may be padded to at least primeP. The
next-stage index remains below the size just allocated to it. -/
theorem jump_step (hx : 10^6 ≤ x) (hp : primeP ≤ h j)
    (old : jump h j ≤ stageSize K x j)
    (cost : h j ≤ K (offerLimit K x j)) :
    jump h (j+1) ≤ stageSize K x (j+1) := by
  let y := K (offerLimit K x j)
  have le : stageSize K x j ≤ y := (E.grows _).trans (K.grows _)
  have big := ((hx.trans (stage_ge _ _ _)).trans le)
  have yp : 2 ≤ y := by omega
  have u := Within.start yp ((Nat.le_refl _).trans (old.trans le))
  have one := Within.start yp (by omega : 1 ≤ y)
  rw [jump]
  exact ((u.add one).add (scalarWithin hp cost)).pay (by omega)

theorem jump_bound (hx : 10^6 ≤ x)
    (charge : ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K x i))
    (j : ℕ) (hj : j ≤ N) : jump h j ≤ stageSize K x j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact jump_step hx (charge i hj).1 (ih (Nat.le_of_succ_le hj)) (charge i hj).2

theorem depth_price (charge : ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K x i)) :
    ∀ i < N, primeP ≤ h i ∧ h i ≤ offerLimit K x N := by
  intro i hi
  refine ⟨(charge i hi).1,?_⟩
  have r : h i ≤ stageSize K x (i+1) := (charge i hi).2.trans (E.grows _)
  exact r.trans ((stage_incr _ _ hi).trans (E.grows _))

/-- At each stage, including the end, the denominator of the current
translation window is bounded before requesting the next answer. -/
theorem width_price {S : Places} (L : Layers)
    (hx : 10^6 ≤ x) (hs : S.card ≤ x) (base : L.base ≤ x)
    (len : L.components = familyLen ↥S)
    (charge : ∀ i < N, primeP ≤ h i ∧ h i ≤ K (offerLimit K x i))
    (j : ℕ) (hj : j ≤ N) :
    4*(2*L.denom (jump h j)) ≤ offerLimit K x j := by
  let y := stageSize K x j
  have xy : x ≤ y := stage_ge _ _ _
  have yp : 2 ≤ y := by omega
  have m := count_small yp (hs.trans xy)
  have e := Within.start yp (jump_bound hx charge j hj)
  have b := Within.start yp (base.trans xy)
  have four := Within.start yp (by omega : 4 ≤ y)
  have one := Within.start yp (by omega : 1 ≤ y)
  have two := Within.start yp yp
  rw [Layers.denom, len]
  exact (four.mul (two.mul (b.mul ((four.mul (m.add one)).pow e)))).pay (by omega)

/-- Clock with six final E steps, including the stagePrice x after N calls. -/
theorem bill (hx : 10^6 ≤ x) (budget : N ≤ x^103) (K : Size) :
    E (selectionDepth (offerLimit K x N)) ≤ H 0 K x := by
  have xp : 2 ≤ x := by omega
  have left := Within.start xp (le_refl x)
  have pow := left.pow (Within.start xp (by omega : 103 ≤ x))
  have hops : N + 6 ≤ count x := by
    have u := (pow.add (Within.start xp (by omega : 6 ≤ x))).pay (by omega)
    exact ((Nat.add_le_add_right budget 6).trans u).trans (Nat.le_succ _)
  have end_step (j : ℕ) : E (stageSize K x j) ≤ stageSize K x (j+1) := charge_next K x j
  have recur (j y : ℕ) (le : y ≤ stageSize K x j) : E y ≤ stageSize K x (j+1) :=
    (E.mono le).trans (end_step j)
  have a := recur _ _ (end_step N)
  have b := recur _ _ a
  have c := recur _ _ b
  have d := recur _ _ c
  have e := recur _ _ d
  exact e.trans (stage_incr K x hops)

#print axioms jump_bound
#print axioms width_price
#print axioms bill
end ConcreteF.TriEnergy.Signed

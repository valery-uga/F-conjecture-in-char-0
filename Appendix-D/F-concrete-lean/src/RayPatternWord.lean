import RayPatternLaw

/-! Mapping a dense word set to the exact reciprocal-amplitude configuration. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.RayLaw
open Combinatorics
noncomputable section
namespace ConcreteF.RayPattern

variable {k : Type*} [Field k] {n : ℕ}
abbrev Alpha (E : Finset (k×k)) := Option (Option ↥E)
abbrev Letters (E : Finset (k×k)) (n : ℕ) := Fin n → Alpha E
variable {E : Finset (k×k)}

omit [Field k] in
theorem alpha_card (E : Finset (k×k)) : Fintype.card (Alpha E) = E.card+2 := by
  simp [Alpha]

def A : Alpha E → k
  | none => 0
  | some none => 0
  | some (some e) => 1/((1/e.val.1)-(1/e.val.2))

def B : Alpha E → k
  | none => 0
  | some none => 1
  | some (some e) => (1/((1/e.val.1)-(1/e.val.2))) * (1/e.val.1)

def shift (g : Alpha E → k) (v : Letters E n) := ∑ i, g (v i)
def idx (s d₀ : k) (v : Letters E n) := -(s + shift A v)/d₀
def amp (r d₀ : k) (v : Letters E n) := r - shift B v/d₀

def free (L : Line (Alpha E) (Fin n)) :=
  Finset.univ.filter (fun j => L.idxFun j = none)

omit [Field k] in
theorem free_pos (L : Line (Alpha E) (Fin n)) : 0 < (free L).card := by
  obtain ⟨i,hi⟩ := L.proper
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

def delta (L : Line (Alpha E) (Fin n)) (d₀ : k) := -((free L).card : k)/d₀

theorem shift_line (L : Line (Alpha E) (Fin n)) (g : Alpha E → k)
    (zero : g none = 0) (a : Alpha E) :
    shift g (L a) = shift g (L none) + (free L).card * g a := by
  have entry (i : Fin n) :
      g (L a i) = g (L none i) + if L.idxFun i = none then g a else 0 := by
    change g ((L.idxFun i).getD a) =
        g ((L.idxFun i).getD none) + if L.idxFun i = none then g a else 0
    cases L.idxFun i <;> simp [zero]
  unfold shift
  simp_rw [entry]
  rw [Finset.sum_add_distrib, ←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem idx_line (L : Line (Alpha E) (Fin n)) (s d₀ : k) (a : Alpha E) :
    idx s d₀ (L a) = idx s d₀ (L none) + delta L d₀ * A a := by
  unfold idx delta
  rw [shift_line L A rfl]
  ring

theorem amp_line (L : Line (Alpha E) (Fin n)) (r d₀ : k) (a : Alpha E) :
    amp r d₀ (L a) = amp r d₀ (L none) + delta L d₀ * B a := by
  unfold amp delta
  rw [shift_line L B rfl]
  ring

variable {χ : RatFunc k → Fin 4} {w h c : k}
  {S : Finset (RatFunc k)} {d : ℕ} {Y Z : Law k}
  {η ε κ : ℝ} {I Xi : Finset k}

def Live (χ : RatFunc k → Fin 4) (h c : k) (Y Z : Law k) (η : ℝ)
    (I Xi : Finset k) (i r : k) :=
   Eligible χ h c Y Z η I i ∧ r ∈ Xi ∧ hits χ h c i r

theorem Live.toSuccess {i r : k} (m : Live χ h c Y Z η I Xi i r) :
    Success χ h c I Xi i r := ⟨m.1.1,m.1.2.1,m.2.1,m.2.2⟩

theorem no_line [CharZero k] (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (en : 0 ≤ ε) (small : ε ≤ η)
    (s r d₀ : k) (dn : d₀ ≠ 0)
    (L : Line (Alpha E) (Fin n))
    (q : ∀ a, Live χ h c Y Z η I Xi (idx s d₀ (L a)) (amp r d₀ (L a))) : False := by
  let i := idx s d₀ (L none)
  let u := amp r d₀ (L none)
  let Δ := delta L d₀
  have nz : Δ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr
    (free_pos L).ne')) dn
  have q₀ : Live χ h c Y Z η I Xi i u := q none
  have ext (a : Alpha E) : Live χ h c Y Z η I Xi (i+Δ*A a) (u+Δ*B a) := by
    have t := q a
    rw [idx_line,amp_line] at t
    exact t
  have second : Live χ h c Y Z η I Xi i (u+Δ) := by
    simpa [A,B] using ext (some none)
  apply no_success T ray en small q₀.1 q₀.toSuccess second.toSuccess (by
    intro eq
    exact nz (add_left_cancel (show u+Δ = u+0 from eq.symm.trans (add_zero u).symm)))
  intro e he
  have t := (ext (some (some ⟨e,he⟩))).toSuccess
  rw [add_sub_cancel_left]
  simpa only [A,B,inc,mul_assoc] using t

def DenseLine (α : Type*) [Fintype α] (n : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set (DensityHalesJewett.Word α (Fin n)), δ ≤ DensityHalesJewett.density A →
    ∃ L : Line α (Fin n), ∀ a, L a ∈ A

theorem no_dense [CharZero k] (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (en : 0 ≤ ε) (small : ε ≤ η)
    (dhj : DenseLine (Alpha E) n (κ*η))
    (s r d₀ : k) (dn : d₀ ≠ 0) :
    prob (fun v : Letters E n => Live χ h c Y Z η I Xi
      (idx s d₀ v) (amp r d₀ v)) < κ*η := by
  by_contra! g
  obtain ⟨L,q⟩ := dhj {v | Live χ h c Y Z η I Xi (idx s d₀ v) (amp r d₀ v)} (by
    unfold prob at g
    rw [Fintype.expect_eq_sum_div_card] at g
    exact g)
  exact no_line T ray en small s r d₀ dn L q

#print axioms no_line
#print axioms no_dense
end ConcreteF.RayPattern

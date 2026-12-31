import ObliqueQuartet

/-!
# Simultaneous tests for the two partners

The two ordered pairs of constants use the same parameter. For each pair
the excluded values other than zero come from three linear equations.
-/

open scoped Classical
open RatFunc (C X)
open ConcreteF.ManyPole.Ray (low)
noncomputable section
namespace ConcreteF.ObliqueQuartet

variable {k : Type*} [Field k] {S : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}
    {a b r s l w : k} {d : ℕ}

structure Safe (a b s l : k) : Prop where
  sample : l ≠ 0
  pole : a*l ≠ 1
  first_zero : first a b l ≠ 0
  first_one : first a b l ≠ 1
  second_zero : second a s l ≠ 0
  second_one : second a s l ≠ 1

def exceptions (a b s : k) : Finset k :=
  {1/a,1/(a-b),s/((s-1)*a)}

def forbidden (r s : k) : Finset k :=
  insert 0 (exceptions 1 r s ∪ exceptions r 1 s)

theorem exceptions_card (a b s : k) : (exceptions a b s).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

theorem forbidden_card (r s : k) : (forbidden r s).card ≤ 7 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (exceptions_card _ _ _)
      (exceptions_card _ _ _))))

theorem safe_of_out (ha : a ≠ 0) (ab : a ≠ b) (hs : s ≠ 1) (hl : l ≠ 0)
    (out : l ∉ exceptions a b s) : Safe a b s l := by
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton,not_or] at out
  have pole : a*l ≠ 1 := fun h => out.1 ((eq_div_iff ha).mpr ((mul_comm _ _).trans h))
  refine ⟨hl,pole,?_,?_,mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr pole),?_⟩
  · intro eq
    apply out.2.1
    rw [eq_div_iff (sub_ne_zero.mpr ab)]
    unfold first at eq
    linear_combination -eq
  · intro eq
    apply mul_ne_zero (sub_ne_zero.mpr ab.symm) hl
    unfold first at eq
    linear_combination eq
  · intro eq
    apply out.2.2
    rw [eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hs) ha)]
    unfold second at eq
    linear_combination eq

theorem safe (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1) (out : l ∉ forbidden r s) :
    Safe 1 r s l ∧ Safe r 1 s l := by
  simp only [forbidden,Finset.mem_insert,Finset.mem_union,not_or] at out
  exact ⟨safe_of_out one_ne_zero hr1.symm hs out.1 out.2.1,
    safe_of_out hr hr1 hs out.1 out.2.2⟩

theorem listed_pair (hr : low w d r) (hs : low w d s) (hl : low w d l) :
    Listed (opSet w (d+4)) 1 r s l ∧ Listed (opSet w (d+4)) r 1 s l :=
  ⟨listed_ops (low.one _ _) hr hs hl,listed_ops hr (low.one _ _) hs hl⟩

theorem force_pair (rule : QuartetsOn S χ)
    (labels : Listed S 1 r s l ∧ Listed S r 1 s l)
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1) (out : l ∉ forbidden r s)
    (h0 : χ 0 = 3) (hX : χ X = 2) (h1 : χ 1 = 1) (hrB : χ (C r) = 1)
    (hsB : χ (C (1-s)*X+C s) = 1) (hsrB : χ (C (1-s)*X+C (s*r)) = 1)
    (hf : χ (C (first 1 r l)*X) = 0) (hg : χ (C (second 1 s l)*X) = 0)
    (hf' : χ (C (first r 1 l)*X) = 0) (hg' : χ (C (second r s l)*X) = 0) :
    χ (partner 1 l⁻¹) = 1 ∧ χ (partner r l⁻¹) = 1 := by
  obtain ⟨u,v⟩ := safe hr hr1 hs out
  have one : χ (C 1) = 1 := by rwa [map_one]
  exact ⟨force rule labels.1 one_ne_zero u.sample u.first_zero u.second_one
      h0 hX one hrB (by rwa [mul_one]) hf hg,
    force rule labels.2 hr v.sample v.first_zero v.second_one h0 hX hrB one hsrB hf' hg'⟩

#print axioms forbidden_card
#print axioms safe
#print axioms listed_pair
#print axioms force_pair
end ConcreteF.ObliqueQuartet

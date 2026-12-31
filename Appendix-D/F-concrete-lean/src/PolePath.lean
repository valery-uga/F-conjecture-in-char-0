import PoleColors
import CRTSmall

/-!
# Two finite paths with a common endpoint

For each proposed number of steps n, all requirements on an intermediate
amplitude t rule out only finitely many values. The same t works for both
paths and every n from 1 to N. This avoids any irrationality test.
-/
open scoped Classical
open ConcreteF.SecondChart
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole.Ray

variable {k : Type*} [Field k] {N : ℕ}

def stride (h t δ : k) (n : ℕ) := (t-h)/((n:k)*δ)
def amplitude (h δ s : k) (j : ℕ) := h + (j:k)*δ*s

def valid (y z q h t δ : k) (N : ℕ) :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
    let s := stride h t δ n
    s ≠ 0 ∧ 1-q*s ≠ 0 ∧
      ∀ j ≤ N, amplitude h δ s j ≠ 0 ∧ factor y z (amplitude h δ s j) s ≠ 0

def radius (N : ℕ) := 8*N*(N+1)

def avoid (y z q h δ : k) (N : ℕ) : Finset k :=
  Finset.univ.biUnion fun ij : Fin N × Fin (N+1) =>
    let a := (((ij.1.val+1:ℕ):k)*δ)
    let l := (ij.2.val:k)*δ
    {h,h+a/q,h-h*a/l,h-h*a/(l-(y-z))}

theorem avoid_card (y z q h δ : k) (N : ℕ) : (avoid y z q h δ N).card ≤ N*(N+1)*4 := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 4) ?_).trans_eq ?_
  · intro i _
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,smul_eq_mul]

variable {y z q h t δ : k}

theorem forbid {a l : k} (ha : a ≠ 0) (hh : h ≠ 0)
    (bad : h + l*((t-h)/a) = 0) : t = h-h*a/l := by
  have hl : l ≠ 0 := by
    rintro rfl
    simp [hh] at bad
  field_simp at bad ⊢
  linear_combination bad

variable [CharZero k]

theorem safe (hh : h ≠ 0) (hd : δ ≠ 0) (out : t ∉ avoid y z q h δ N) :
    valid y z q h t δ N := by
  rintro (_|n) pos le
  · omega
  let a := (((n+1:ℕ):k)*δ)
  have ha : a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd
  have ok (j : ℕ) (hj : j ≤ N) :
      t ≠ h ∧ t ≠ h+a/q ∧ t ≠ h-h*a/((j:k)*δ) ∧ t ≠ h-h*a/((j:k)*δ-(y-z)) := by
    have b : t ∉ ({h,h+a/q,h-h*a/((j:k)*δ),h-h*a/((j:k)*δ-(y-z))} : Finset k) :=
      fun e => out (Finset.mem_biUnion.mpr ⟨(⟨n,by omega⟩,⟨j,by omega⟩),Finset.mem_univ _,e⟩)
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using b
  obtain ⟨ne,nd,_⟩ := ok 0 (Nat.zero_le _)
  refine ⟨div_ne_zero (sub_ne_zero.mpr ne) ha,?_,?_⟩
  · change 1-q*((t-h)/a) ≠ 0
    intro eq
    have nq : q ≠ 0 := by rintro rfl; simp at eq
    apply nd
    rw [← sub_eq_iff_eq_add', eq_div_iff nq]
    field_simp at eq
    linear_combination -eq
  intro j hj
  obtain ⟨_,_,n1,n2⟩ := ok j hj
  refine ⟨fun e => n1 (forbid ha hh e),fun e => n2 (forbid ha hh ?_)⟩
  change h + (j:k)*δ*((t-h)/a) - (y-z)*((t-h)/a) = 0 at e
  linear_combination e

theorem joint (y z q h g δ w : k) (N : ℕ) (hh : h ≠ 0) (hg : g ≠ 0) (hd : δ ≠ 0) :
    ∃ t, C t ∈ opSet w (radius N) ∧ valid y z q h t δ N ∧ valid y z q g t δ N := by
  let bad := avoid y z q h δ N ∪ avoid y z q g δ N
  have cap : bad.card ≤ radius N :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add (avoid_card _ _ _ _ _ _)
      (avoid_card _ _ _ _ _ _)).trans_eq (by unfold radius; ring))
  let f : Fin (radius N+1) → k := fun i => (i.val:k)
  have inj : Function.Injective f := fun i j e => Fin.ext (Nat.cast_injective (R:=k) e)
  have ex : ∃ i, f i ∉ bad := by
    by_contra! all
    have sub : Finset.univ.image f ⊆ bad := Finset.image_subset_iff.mpr (fun i _ => all i)
    have v := (Finset.card_le_card sub).trans cap
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ,Fintype.card_fin] at v
    omega
  obtain ⟨i,hi⟩ := ex
  obtain ⟨a,b⟩ := not_or.mp (mt Finset.mem_union.mpr hi)
  refine ⟨f i,?_,safe hh hd a,safe hg hd b⟩
  rw [show f i = (i.val:k) from rfl,map_natCast]
  exact opSet_mono _ (Nat.le_of_lt_succ i.isLt) (CRT.nat_depth w _)

#print axioms joint
end ConcreteF.ManyPole.Ray

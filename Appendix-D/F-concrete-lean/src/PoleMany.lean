import PoleFlat

/-!
# Finite many-poles estimate for abstract events

The test depths are 0 to N+1. Comparing a pair costs one depth
step. Moving a missed row needs a forward step at 0 and an inverse
step at each of the candidate poles.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.ManyPole

variable {J K : Type*} [Fintype J] [AddGroup K] {N : ℕ} {w : J → ℝ} {β : ℝ}

def indices (s : Fin N → K) : Finset K :=
  insert 0 (Finset.univ.image s ∪ Finset.univ.image (fun ij : Fin N × Fin N => s ij.1 + s ij.2))

def lone (s : Fin N → K) (D : ℕ → K → J → Prop) (x : J) :=
  D (N+1) 0 x ∧ ∀ i, ¬D 0 (s i) x

def rows (s : Fin N → K) (D : ℕ → K → J → Prop) (n : ℕ) (i : Fin N) :=
  D (n+1) (s i)

def moved (s : Fin N → K) (D : ℕ → K → J → Prop) (n : ℕ) (i j : Fin N) :=
  D (n+1) (s j + s i)

theorem size (enough : 2 ≤ (N:ℝ)*error β) :
    0 < N ∧ (N:ℝ)⁻¹ ≤ error β := by
  have p : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at enough
    norm_num at enough
  refine ⟨p,?_⟩
  rw [inv_eq_one_div,div_le_iff₀ (by exact_mod_cast p : (0:ℝ) < N),mul_comm]
  exact le_trans (by norm_num) enough

theorem bound (s : Fin N → K) (D : ℕ → K → J → Prop)
    (inj : Function.Injective s) (nz : ∀ i, s i ≠ 0)
    (bp : 0 < β) (b1 : β ≤ 1) (enough : 2 ≤ (N:ℝ)*error β)
    (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1)
    (two : Compare (indices s) D w N (error β))
    (one : ∀ n < N, ∀ i, mass w (lone s D) ≤ error β +
      mass w (miss (rows s D n) (moved s D n) i)) :
    mass w (lone s D) < β := by
  obtain ⟨hn,nr⟩ := size enough
  have s0 : (0:K) ∈ indices s := Finset.mem_insert_self _ _
  have sm (i) : s i ∈ indices s :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem s
      (Finset.mem_univ i)))
  have tm (i j) : s j + s i ∈ indices s :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩))
  obtain ⟨n,lt,m,mp,lo,hi⟩ := stable (indices s) D hn nr pos unit (sm ⟨0,hn⟩)
    s0 (nz _) two
  refine lt_of_le_of_lt (loss (rows s D n) (moved s D n) hn pos unit
    (half_pos bp) (one n lt) ?_) (price bp b1 enough)
  intro i
  refine oscillation _ _ hn pos unit mp (by unfold error; positivity) ?_ ?_ ?_
  · exact fun j k ne => hi _ (sm j) _ (sm k) (inj.ne ne)
  · intro j k ne
    exact hi _ (tm i j) _ (tm i k) (fun h => ne (inj (add_right_cancel h)))
  · exact fun j k => lo _ (sm j) _ (tm i k)

#print axioms bound
end ConcreteF.ManyPole

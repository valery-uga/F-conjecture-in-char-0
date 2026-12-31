import StarsHash
import StarsOps

/-!
# Translations of the two paired stars

The original colors are read on a finite row and the transformed
colors on an enlarged row. For each index i the two readings in
position i after the transformation recover precisely the two
original spokes of the tricolored triangle.
-/

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.Stars

variable {k : Type*} [Field k] {N M : ℕ} {x y z : RatFunc k}

def actIndices (x y : RatFunc k) (N : ℕ) (c : RatFunc k → Fin 4) :=
  Finset.univ.filter (fun j : Fin N => c (probe x y j) ≠ 0)

def active (x y z : RatFunc k) (N : ℕ) (c : RatFunc k → Fin 4) :=
  actIndices x y N c ∪ actIndices x z N c

variable [CharZero k]

def moved (x : RatFunc k) (c : RatFunc k → Fin 4) (i : Fin N) :=
  c ∘ ⇑((dilate x i)⁻¹)

theorem moved_probe (x y : RatFunc k) (c : RatFunc k → Fin 4) (i j : Fin N) :
    moved x c i (probe x y j) = c (scaled x y i j) := by
  simp only [moved,Function.comp_apply,dilate_inv_probe]

theorem moved_self (x y : RatFunc k) (c : RatFunc k → Fin 4) (i : Fin N) :
    moved x c i (probe x y i) = c y := by
  simp only [moved,Function.comp_apply,dilate_inv_self]

theorem moved_center (x : RatFunc k) (c : RatFunc k → Fin 4) (i : Fin N) :
    moved x c i x = c x := by
  simp only [moved,Function.comp_apply,dilate_inv_center]

variable {c : RatFunc k → Fin 4}

theorem active_self (i : Fin N) (h : sparse x y z M N c) :
    i ∈ active x y z N (moved x c i) := by
  apply Finset.mem_union.mpr
  refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
  rw [moved_self,h.2.1]
  decide

theorem count_ray {y' : RatFunc k} (i : Fin N) (h : sparse x y z M N c)
    (hne : y' ≠ x) (inc : ∀ j, scaled x y' i j ∈ marks x y z N) :
    (actIndices x y' N (moved x c i)).card ≤ M := by
  refine (Finset.card_le_card_of_injOn (scaled x y' i) ?_
    (scaled_injective hne i).injOn).trans h.2.2.2
  intro j hj
  refine Finset.mem_filter.mpr ⟨inc j,?_⟩
  rw [← moved_probe x y' c i j]
  exact (Finset.mem_filter.mp hj).2

theorem active_card (i : Fin N) (h : sparse x y z M N c) :
    (active x y z N (moved x c i)).card ≤ 2*M := by
  have hy : y ≠ x := by
    intro he
    exact (show (2:Fin 4) ≠ 1 by decide) (h.2.1.symm.trans ((congrArg c he).trans h.1))
  have hz : z ≠ x := by
    intro he
    exact (show (3:Fin 4) ≠ 1 by decide) (h.2.2.1.symm.trans ((congrArg c he).trans h.1))
  rw [two_mul]
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · refine count_ray i h hy ?_
    intro j
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩)))
  · refine count_ray i h hz ?_
    intro j
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩)))

theorem isolated_lone (i : Fin N) (h : sparse x y z M N c)
    (s : Finset (Fin N)) (hi : i ∈ s)
    (iso : ∀ j ∈ active x y z N (moved x c i), j ∈ s → j = i) :
    lone x (sample x y z s) (moved x c i) := by
  refine ⟨(moved_center _ _ _).trans h.1,⟨probe x y i,
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hi)),
    (moved_self _ _ _ _).trans h.2.1⟩,⟨probe x z i,
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hi)),
    (moved_self _ _ _ _).trans h.2.2.1⟩,?_⟩
  intro r hr hc
  have hn : moved x c i r ≠ 0 := hc ▸ (by decide : (1:Fin 4) ≠ 0)
  rcases Finset.mem_union.mp hr with hy|hz
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have he : j ∈ active x y z N (moved x c i) := Finset.mem_union.mpr
      (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    rw [iso j he hj,moved_self,h.2.1] at hc
    contradiction
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have he : j ∈ active x y z N (moved x c i) := Finset.mem_union.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    rw [iso j he hj,moved_self,h.2.2.1] at hc
    contradiction

/-- The two arrays have the same weights along each of the embeddings.
Only pointwise transport of the colors is required. -/
theorem sparse_transport {A J : Type*} [Fintype A] [Fintype J]
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (c : A → RatFunc k → Fin 4) (c' : J → RatFunc k → Fin 4)
    (L : Fin N → A ↪ J) (wt : ∀ i a, u (L i a) = w a)
    (movement : ∀ i a, c' (L i a) = moved x (c a) i)
    (hM : 0 < M) (hN : 0 < N)
    (hitBound : ∀ s : Finset (Fin N), mass u (fun q => lone x (sample x y z s) (c' q)) ≤ 2) :
    mass w (fun a => sparse x y z M N (c a)) ≤ 8*(M:ℝ)^2 / N := by
  have raw := hash_bound w hw u hu L wt (fun q => active x y z N (c' q))
    (fun a => sparse x y z M N (c a)) (Nat.mul_pos (by decide : 0 < 2) hM)
    (fun i a h => by rw [movement]; exact active_self i h)
    (fun i a h => by rw [movement]; exact active_card i h)
    (fun s q => lone x (sample x y z s) (c' q))
    (fun i a h s hi iso => by
      rw [movement] at iso ⊢
      exact isolated_lone i h s hi iso)
    hitBound
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN),mul_comm]
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at raw
  exact raw.trans_eq (by ring)

#print axioms isolated_lone
#print axioms active_card
#print axioms sparse_transport
end ConcreteF.Stars

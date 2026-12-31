import FolnerLaw
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.NAry

/-!
# Extracting one set from a finite almost invariant law

The level sets are indexed by integer multiplicities. On summing all
outgoing boundaries, each point is counted exactly the positive part
of its gain in multiplicity. Taking the set of all points with positive
gain as a test in Near proves a bound independent of the size of the law.
-/

open Finset
open scoped Classical
noncomputable section
namespace ConcreteF.Motions
variable {G : Type*} [Group G]

def excess (S : Finset G) (g : G) : ℕ := (S.filter fun x => g*x ∉ S).card

namespace Law
section
omit [Group G]

def mult {I : Type*} [Fintype I] (f : I → G) (x : G) : ℕ :=
  (univ.filter fun i => f i = x).card

theorem mult_le {I : Type*} [Fintype I] (f : I → G) (x : G) :
    mult f x ≤ Fintype.card I := card_le_univ _

theorem sum_mult {I : Type*} [Fintype I] (f : I → G) (T : Finset G) (ht : ∀ i, f i ∈ T)
    (r : G → ℕ) : ∑ x ∈ T, mult f x * r x = ∑ i, r (f i) := by
  simp only [mult,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq,if_pos (ht _)]

def level (A : Law G) (j : ℕ) : Finset G :=
  (univ.image A.draw).filter fun x => j < mult A.draw x

theorem mem_level {A : Law G} {j : ℕ} {x : G} :
    x ∈ level A j ↔ j < mult A.draw x := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le j |>.trans_lt h)
  exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩

theorem count_levels (A : Law G) :
    ∑ j ∈ range A.fint.card, (A.level j).card = A.fint.card := by
  let S := univ.image A.draw
  have h : ∀ i, A.draw i ∈ S := fun i => mem_image_of_mem _ (mem_univ i)
  simp only [level,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ S, mult A.draw x * 1 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← card_filter,mul_one]
      have e : (range A.fint.card).filter (fun j => j < mult A.draw x) =
          range (mult A.draw x) := by
        ext j
        rw [mem_filter,mem_range,mem_range]
        exact and_iff_right_of_imp (fun hj => hj.trans_le (mult_le _ _))
      rw [e,card_range]
    _ = _ := by rw [sum_mult _ _ h (fun _ => 1)]; simp

end

theorem excess_by_gain (A : Law G) (g : G) (T : Finset G)
    (ht : ∀ i, g * A.draw i ∈ T) (j : ℕ) :
    excess (A.level j) g =
      (T.filter (fun y => mult A.draw y ≤ j ∧ j < mult (fun i => g * A.draw i) y)).card := by
  have eq (x : G) : mult (fun i => g * A.draw i) (g*x) = mult A.draw x := by
    simp only [mult,mul_right_inj]
  apply card_bij (fun x _ => g*x)
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp a).1
    rw [mem_filter,eq]
    exact ⟨ht i, le_of_not_gt (mt mem_level.mpr b), mem_level.mp a⟩
  · exact fun _ _ _ _ h => mul_left_cancel h
  · intro y hy
    obtain ⟨_,l,r⟩ := mem_filter.mp hy
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) r)
    have h := (mem_filter.mp hi).2
    change g * A.draw i = y at h
    subst y
    rw [eq] at r
    exact ⟨A.draw i,mem_filter.mpr ⟨mem_level.mpr r, mt mem_level.mp (not_lt.mpr l)⟩,rfl⟩

theorem sum_excess (A : Law G) (g : G) (T : Finset G)
    (ht : ∀ i, g * A.draw i ∈ T) :
    (∑ j ∈ range A.fint.card, excess (A.level j) g) =
      ∑ y ∈ T, (mult (fun i => g * A.draw i) y - mult A.draw y) := by
  simp only [excess_by_gain A g T ht,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← card_filter]
  let a := mult A.draw y
  let b := mult (fun i => g * A.draw i) y
  have e : (range A.fint.card).filter (fun j => a ≤ j ∧ j < b) = Ico a b := by
    ext j
    rw [mem_filter,mem_range,mem_Ico]
    exact and_iff_right_of_imp (fun h => h.2.trans_le (mult_le _ _))
  rw [e,Nat.card_Ico]

theorem exits {A : Law G} {D e : ℕ} {g : G} (near : A.Near D e g) :
    D * (∑ j ∈ range A.fint.card, excess (A.level j) g) ≤ A.fint.card * e := by
  let f := fun i => g * A.draw i
  let T := (univ.image A.draw) ∪ (univ.image f)
  have t : ∀ i, f i ∈ T := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have s : ∀ i, A.draw i ∈ T := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  let r := fun x => if mult A.draw x < mult f x then (1:ℕ) else 0
  have cmp := near r (by intro x; unfold r; split <;> omega)
  have iden : (∑ j ∈ range A.fint.card, excess (A.level j) g) + (∑ i, r (A.draw i)) =
      ∑ i, r (f i) := by
    rw [sum_excess A g T t,← sum_mult _ T s r,← sum_mult _ T t r,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    change mult f x - mult A.draw x + mult A.draw x * r x = mult f x * r x
    unfold r
    split <;> simp only [mul_one,mul_zero] <;> omega
  change D * (∑ i, r (f i)) ≤ _ at cmp
  rw [← iden,Nat.mul_add] at cmp
  omega

theorem choose_level {A : Law G} {D e d : ℕ} (S : Finset G)
    (nears : ∀ g ∈ S, A.Near D e g) (hd : d*S.card*e ≤ D) (p : 0 < D) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ g ∈ F, ∃ i, A.draw i = g) ∧
      d * (∑ g ∈ S, excess F g) ≤ F.card := by
  let R := range A.fint.card
  have bound : (∑ j ∈ R, d * (∑ g ∈ S, excess (A.level j) g)) ≤
      ∑ j ∈ R, (A.level j).card := by
    rw [count_levels, ← mul_sum, sum_comm]
    apply Nat.le_of_mul_le_mul_left _ p
    rw [Nat.mul_left_comm, mul_sum]
    calc
      _ ≤ d * ∑ _ ∈ S, A.fint.card * e := by
        exact Nat.mul_le_mul_left _ (sum_le_sum (fun g hg => exits (nears g hg)))
      _ = d * S.card * e * A.fint.card := by
        rw [sum_const,smul_eq_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  have pos : (∑ j ∈ R, (A.level j).card) ≠ 0 := by
    rw [count_levels]
    exact Fintype.card_pos.ne'
  obtain ⟨l,hl,hn⟩ := exists_ne_zero_of_sum_ne_zero pos
  by_contra no
  have big (j : ℕ) (h : (A.level j).card ≠ 0) :
      (A.level j).card < d * ∑ g ∈ S, excess (A.level j) g := by
    apply lt_of_not_ge
    intro ht
    refine no ⟨A.level j,card_pos.mp (Nat.pos_of_ne_zero h),?_,ht⟩
    intro g hg
    obtain ⟨i,_,e'⟩ := mem_image.mp (mem_filter.mp hg).1
    exact ⟨i,e'⟩
  refine bound.not_gt (sum_lt_sum (fun j _ => ?_) ⟨l,hl,big _ hn⟩)
  by_cases z : (A.level j).card = 0
  · rw [z]; exact Nat.zero_le _
  exact (big j z).le

end Law

theorem expand {S F : Finset G} {d : ℕ} (h : d * (∑ g ∈ S, excess F g) ≤ F.card) :
    d * (S.image₂ (·*·) F).card ≤ (d+1) * F.card := by
  let B := fun g : G => (F.filter (fun x => g*x ∉ F)).image (fun x => g*x)
  have sub : S.image₂ (·*·) F ⊆ F ∪ S.biUnion B := by
    intro y hy
    obtain ⟨g,hg,x,hx,rfl⟩ := mem_image₂.mp hy
    by_cases hz : g*x ∈ F
    · exact mem_union_left _ hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩⟩)
  have t : (S.biUnion B).card ≤ ∑ g ∈ S, excess F g :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have q := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left t _))
  rw [Nat.add_mul,one_mul]
  exact (Nat.mul_le_mul_left d q).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left h _)

#print axioms Law.choose_level
#print axioms expand
end ConcreteF.Motions

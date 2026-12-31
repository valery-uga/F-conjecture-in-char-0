import ObserveSample

/-! Elementary symmetric sums of commuting positive contractions. -/
open scoped Classical
open Finset ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G I : Type*} [Field k] [CommGroup G] {T : Table k} {D : G →* Posn k}
    {P : I → Op G}

def elem (P : I → Op G) (S : Finset I) (n : ℕ) :=
  ∑ J ∈ S.powersetCard n, ∏ i ∈ J, P i

theorem elem_insert {S : Finset I} {a : I} (ha : a ∉ S) (n : ℕ) :
    elem P (insert a S) (n+1) = elem P S (n+1) + P a * elem P S n := by
  have miss (J) (h : J ∈ S.powersetCard n) : a ∉ J :=
    fun m => ha ((mem_powersetCard.mp h).1 m)
  have dis : Disjoint (S.powersetCard (n+1)) ((S.powersetCard n).image (insert a)) := by
    rw [disjoint_left]
    intro J h k
    obtain ⟨U,_,rfl⟩ := mem_image.mp k
    exact ha ((mem_powersetCard.mp h).1 (mem_insert_self _ _))
  have inj : Set.InjOn (fun J : Finset I => insert a J) (↑(S.powersetCard n) : Set (Finset I)) := by
    intro J h K g eq
    simpa only [erase_insert (miss J h),erase_insert (miss K g)] using
      congrArg (fun L : Finset I => L.erase a) eq
  unfold elem
  rw [powersetCard_succ_insert ha,sum_union dis,sum_image inj,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun J h => prod_insert (miss J h))

theorem elem_good (g : ∀ i, Spectral.Good T D (P i)) (S : Finset I) (n : ℕ) :
    Spectral.Good T D (elem P S n) :=
  good_sum T D _ _ fun _ _ => good_prod T D _ _ fun i _ => g i

theorem penalties (g : ∀ i, Spectral.Good T D (P i))
    (c : ∀ i, Spectral.Good T D (1-P i)) (S : Finset I) :
    Spectral.Good T D (1 + elem P S 2 - ∑ i ∈ S, P i) ∧
    Spectral.Good T D (1 + 1 + elem P S 3 - ∑ i ∈ S, P i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty,sub_zero]
    exact ⟨(good_one T D).add (elem_good g _ _),((good_one T D).add (good_one T D)).add (elem_good g _ _)⟩
  | @insert a S ha ih =>
    have one : elem P S 1 = ∑ i ∈ S, P i := by simp [elem,powersetCard_one]
    rw [elem_insert ha 1,elem_insert ha 2,sum_insert ha,one]
    constructor
    · convert ((c a).mul ih.1).add ((g a).mul (elem_good g S 2)) using 1
      ring
    convert ((c a).mul ih.2).add ((g a).mul (ih.1.add (elem_good g S 3))) using 1
    ring

#print axioms penalties
end ConcreteF.Windows.Observe

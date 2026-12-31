import Stars
import FRMomEnergyVec

/-!
# The row counts and the global weighted form of the paired-star estimate

A row transverse to both spokes contains at most two of the probe
points. Any finite list of witness rows may be included in the set
of rows with at most one added row per witness.
-/

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Stars

variable {k : Type*} [Field k] {x y z a b : RatFunc k}

theorem transverse_intersection (hy : ¬runs x b y)
    {u v : RatFunc k} (hu : runs x (y-x) u) (hv : runs x (y-x) v)
    (hu' : runs a b u) (hv' : runs a b v) : u = v := by
  by_contra ne
  have eq (q : RatFunc k) : runs x (y-x) q ↔ runs a b q :=
    (same_run hu hv ne q).trans (same_run hu' hv' ne q).symm
  obtain ⟨s,hs⟩ := (eq _).mp (base_runs x (y-x))
  obtain ⟨t,ht⟩ := (eq _).mp (last_runs x y)
  exact hy ⟨t-s,by rw [map_sub,ht,hs]; ring⟩

theorem marks_on_spokes (N : ℕ) {u : RatFunc k} (hu : u ∈ marks x y z N) :
    runs x (y-x) u ∨ runs x (z-x) u := by
  rcases Finset.mem_insert.mp hu with rfl|h
  · exact Or.inl (base_runs _ _)
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨_,rfl⟩
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨_,rfl⟩

theorem at_most_two {s : Finset (RatFunc k)}
    (hy : ¬runs x b y) (hz : ¬runs x b z)
    (hu : ∀ v ∈ s, runs x (y-x) v ∨ runs x (z-x) v) (a : RatFunc k) :
    (s.filter (runs a b)).card ≤ 2 := by
  let r := s.filter (runs a b)
  have atMost (t : RatFunc k) (ht : ¬runs x b t) :
      (r.filter (runs x (t-x))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u h₁ v h₂
    obtain ⟨h₁',h₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂',h₂⟩ := Finset.mem_filter.mp h₂
    exact transverse_intersection ht h₁ h₂ (Finset.mem_filter.mp h₁').2 (Finset.mem_filter.mp h₂').2
  have sub : r ⊆ r.filter (runs x (y-x)) ∪ r.filter (runs x (z-x)) := by
    intro u h
    rcases hu u (Finset.mem_filter.mp h).1 with g|g
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨h,g⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨h,g⟩))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (atMost y hy) (atMost z hz)))

theorem marks_two_per_row (hy : ¬runs x b y) (hz : ¬runs x b z) (N : ℕ) (a : RatFunc k) :
    ((marks x y z N).filter (runs a b)).card ≤ 2 :=
  at_most_two hy hz (fun _ hu => marks_on_spokes _ hu) a

theorem marks_frame {o r : RatFunc k} (hx : x ∈ sectionPlane o r)
    (hy : y ∈ sectionPlane o r) (hz : z ∈ sectionPlane o r) (N : ℕ) :
    ∀ u ∈ marks x y z N, u ∈ sectionPlane o r := by
  intro u hu
  rcases marks_on_spokes N hu with h|h
  · exact includes_run hx hy h
  · exact includes_run hx hz h

theorem row_count (f : RatFunc k → k) (witness : Finset (RatFunc k))
    (x y z : RatFunc k) (N : ℕ) :
    (insert 0 (((marks x y z N) ∪ witness).image f)).card ≤
      2*N^2+1 + witness.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (marks_card _ _ _ _) le_rfl))) _)

#print axioms marks_two_per_row
#print axioms marks_frame
end ConcreteF.Stars

namespace ConcreteF.Table
open ConcreteF.Stars

variable {k : Type*} [Field k] [CharZero k] (T : Table k) {w : k} {d a b N M : ℕ}
  {x y z o r : RatFunc k} {U : Finset (Posn k)}

/-- A witness may be defined on the entire table and have any finite
support inside the starting expansion. -/
theorem stars_sqNorm (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a)
    (hx : x ∈ opSet w b) (hy : y ∈ opSet w b) (hz : z ∈ opSet w b)
    (hr : r ≠ 0) (xf : x ∈ sectionPlane o r) (yf : y ∈ sectionPlane o r)
    (zf : z ∈ sectionPlane o r) (hM : 0 < M) (hN : 0 < N)
    (hd : b+N+a+6 ≤ d) (p : Paint)
    (Q : T.Point → Prop)
    (sub : ∀ i, Q i → sparse x y z M N (p.val ∘ T.read i))
    (f : T.Point → ℝ) (bound : ∀ i, Q i → f i ^ 2 ≤ 1)
    (supp : ∀ i, i.1 ∉ U → f i = 0) :
    sqNorm T (fun i => flag (Q i) * f i) ≤ 8*(M:ℝ)^2 / N := by
  rw [sqNorm_rows T U _ (fun i hi => by rw [supp i hi,mul_zero])]
  refine le_trans ?_ (T.stars_weight test size hU hx hy hz hr xf yf zf hM hN hd p
    (Q ∘ row T U) (fun i => sub (row T U i)) (f ∘ row T U)
    (fun i => bound (row T U i)))
  apply wgt_mono (T.W_nn U)
  intro i
  change (flag (Q (row T U i)) * f (row T U i))^2 ≤
    flag (Q (row T U i)) * f (row T U i)^2
  by_cases hi : Q (row T U i) <;> simp [hi]

#print axioms stars_sqNorm
end ConcreteF.Table

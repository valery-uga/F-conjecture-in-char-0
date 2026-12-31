import WrongColor

/-!
# A side common to four triangles

Take two points off a line L and four distinct points on L. Use only
two disjoint pairs from the four and the two off-line choices. If L
is never selected, two selected sides through each off-line point
must be distinct. Thus three selected sides are nonconcurrent.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.FixedPencil

variable {k : Type*} [Field k] {u v w x y z : Pt k}

theorem unique (a : OnGraph u x) (b : OnGraph u y) (p : OnGraph v x) (q : OnGraph v y)
    (ne : x ≠ y) : u = v := by
  unfold OnGraph at *
  have n : x.1-y.1 ≠ 0 := by
    intro eq
    have f := sub_eq_zero.mp eq
    exact ne (Prod.ext f (by rw [a,b,f]))
  have slope : u.2 = v.2 := by
    apply mul_right_cancel₀ n
    linear_combination p - a + b - q
  exact Prod.ext (by linear_combination p - a - x.1*slope) slope

theorem through (a : OnGraph u x) (b : OnGraph v x) (ne : u ≠ v)
    (h : det w u v = 0) : OnGraph w x := by
  unfold OnGraph at *
  have n : u.2-v.2 ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    exact ne (Prod.ext (by linear_combination b - a - x.1*eq) eq)
  apply mul_right_cancel₀ n
  unfold det at h
  linear_combination (w.2-v.2) * a + (u.2-w.2) * b - h

theorem other {L : Pt k} (ly : OnGraph L y) (lz : OnGraph L z) (ne : y ≠ z)
    (s : Side u x y z) (out : u ≠ L) :
    OnGraph u x ∧ (OnGraph u y ∨ OnGraph u z) := by
  rcases s with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨a,.inl b⟩
  · exact ⟨a,.inr b⟩
  exact (out (unique a b ly lz ne)).elim

structure Four (L : Pt k) (Y Z : Fin 2 → Pt k) : Prop where
  left : ∀ i, OnGraph L (Y i)
  right : ∀ i, OnGraph L (Z i)
  cross : ∀ i j, Y i ≠ Z j
  yy : Y 0 ≠ Y 1
  zz : Z 0 ≠ Z 1

variable {L : Pt k} {A Y Z : Fin 2 → Pt k}

theorem Four.distinct (g : Four L Y Z) (u : Fin 2 → Pt k)
    (side : ∀ i, Side (u i) x (Y i) (Z i)) (off : ∀ i, u i ≠ L) :
    OnGraph (u 0) x ∧ OnGraph (u 1) x ∧ u 0 ≠ u 1 := by
  have h (i) := other (g.left i) (g.right i) (g.cross i i) (side i) (off i)
  refine ⟨(h 0).1,(h 1).1,?_⟩
  intro eq
  have a := (h 0).2
  have b := (h 1).2
  rw [← eq] at b
  apply off 0
  rcases a with a|a <;> rcases b with b|b
  · exact unique a b (g.left _) (g.left _) g.yy
  · exact unique a b (g.left _) (g.right _) (g.cross _ _)
  · exact unique a b (g.right _) (g.left _) (g.cross _ _).symm
  exact unique a b (g.right _) (g.right _) g.zz

abbrev ChoiceIndex := Fin 2 × Fin 2

theorem alternative (g : Four L Y Z) (ne : A 0 ≠ A 1) (u : ChoiceIndex → Pt k)
    (side : ∀ i, Side (u i) (A i.1) (Y i.2) (Z i.2)) :
    (∃ i, u i = L) ∨ ∃ i j l, det (u i) (u j) (u l) ≠ 0 := by
  by_cases direct : ∃ i, u i = L
  · exact .inl direct
  right
  push Not at direct
  obtain ⟨a,b,n⟩ := g.distinct (x:=A 0) (fun i => u (0,i))
    (fun i => side (0,i)) (fun i => direct (0,i))
  obtain ⟨c,d,m⟩ := g.distinct (x:=A 1) (fun i => u (1,i))
    (fun i => side (1,i)) (fun i => direct (1,i))
  by_contra! all
  exact m (unique (through a b n (all _ _ _)) c (through a b n (all _ _ _)) d ne)

#print axioms alternative
end ConcreteF.FixedPencil

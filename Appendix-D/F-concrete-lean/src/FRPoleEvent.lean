import FRPolePair
import LocalEightArrayLines

/-!
# Every failed finite period yields a tricolored horizontal triangle

The pole point is shared by the two quartets. All color conclusions
are stated in the original naming. Only a finite set of absences of the
two constant colors is tested.
-/

open scoped Classical
open ConcreteF.SecondChart ConcreteF.Final ConcreteF.Final.PoleData
open RationalSections.LabelHeight RationalSections.Compactness
open RatFunc (C X)
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k]

def MissingOn (c : k) (S : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) :=
  ∀ R ∈ S, InPole c R → Varies R → χ R ≠ χ 0 ∧ χ R ≠ χ 1

namespace PolePair

def Obstruction (D : PolePair k) (j : Bool) (χ : RatFunc k → Fin 4) :=
  (χ (C (D.center j)) = χ 0 ∨ χ (C (D.center j)) = χ 1) ∧
    seen {C (D.center j),D.aux,D.x} χ

private theorem logical_step : ∀ z y x p : Fin 4,
    ((z = 2 ∧ y = 3) ∨ (z = 3 ∧ y = 2)) → p ≠ 2 → p ≠ 3 →
    (z ≠ y → z ≠ x → y ≠ x → p = z ∨ p = y ∨ p = x) →
    ¬ (x = 1 ↔ p = 1) →
    ∃ i : Bool, let b := if i then y else z;
                 (b = 2 ∨ b = 3) ∧ ({b,p,x} : Finset (Fin 4)) = {1,2,3} := by
  intro z y x p names p2 p3 step fail
  have diff : z ≠ y := by omega
  have eq : x = z ∨ x = y := by
    by_contra! h
    rcases step diff h.1.symm h.2.symm with e|e|e
    · omega
    · omega
    subst p
    exact fail Iff.rfl
  have h1 : p = 1 := by
    by_contra ne
    apply fail
    constructor <;> intro <;> omega
  subst p
  rcases names with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases eq with rfl|rfl
  · exact ⟨true,by decide⟩
  · exact ⟨false,by decide⟩
  · exact ⟨true,by decide⟩
  exact ⟨false,by decide⟩

theorem obstruction {D : PolePair k} (h : D.Regular)
    {χ : RatFunc k → Fin 4} {S : Finset (RatFunc k)} (hq : QuartetsOn S χ)
    (labels : D.Listed S) (miss : χ D.aux ≠ χ 0 ∧ χ D.aux ≠ χ 1)
    (p : Paint) (h0 : p.val (χ 0) = 2) (h1 : p.val (χ 1) = 3)
    (endpoints : (p.val (χ (C D.z)) = 2 ∧ p.val (χ (C D.y)) = 3) ∨
      (p.val (χ (C D.z)) = 3 ∧ p.val (χ (C D.y)) = 2))
    (fail : ¬ (p.val (χ D.x) = 1 ↔ p.val (χ D.aux) = 1)) :
    ∃ j, D.Obstruction j χ := by
  obtain ⟨z,y,x,a⟩ := labels
  have hq' := hq _ z _ y _ x _ a _ h.quartet
  obtain ⟨j,hj⟩ := logical_step _ _ _ _ endpoints
    (fun e => miss.1 (p.val.injective (e.trans h0.symm)))
    (fun e => miss.2 (p.val.injective (e.trans h1.symm)))
    (by
      intro zy zx yx
      rcases hq' (fun e => zy (congrArg _ e)) (fun e => zx (congrArg _ e))
        (fun e => yx (congrArg _ e)) with h|h|h
      · exact Or.inl (congrArg _ h)
      · exact Or.inr (Or.inl (congrArg _ h))
      exact Or.inr (Or.inr (congrArg _ h))) fail
  have c : p.val (χ (C (D.center j))) = if j then p.val (χ (C D.y)) else p.val (χ (C D.z)) :=
    by cases j <;> rfl
  refine ⟨j,?_,?_⟩
  · rcases hj.1 with e | e
    · exact Or.inl (p.val.injective (c.trans (e.trans h0.symm)))
    exact Or.inr (p.val.injective (c.trans (e.trans h1.symm)))
  apply (paint_iff p _ _).mp
  rw [seen_three]
  simp only [Function.comp_apply,c]
  exact hj.2

/-- Finite comparison pair. i=false for the original ray parameter;
i=true for the parameter with the proposed period added. -/
def compare (z : Bool) (c y r : k) (i : Bool) :=
  if i then second z c y r else first z c r

@[simp] theorem compare_c (z : Bool) (c y r : k) (i : Bool) : (compare z c y r i).c = c := by
  cases i <;> rfl

theorem regular_compare {z : Bool} {c y r : k} (ne : c - endpoint k z ≠ 0)
    (h : regularBeta c (endpoint k z) y r) (i : Bool) :
    (compare z c y r i).Regular := by
  cases i
  · exact (regular_pair ne h).1
  exact (regular_pair ne h).2

theorem comparison {χ : RatFunc k → Fin 4} {S : Finset (RatFunc k)}
    (hq : QuartetsOn S χ) {z : Bool} {c y r : k} (ne : c - endpoint k z ≠ 0)
    (h : regularBeta c (endpoint k z) y r) (missing : MissingOn c S χ)
    (listed : ∀ i, (compare z c y r i).Listed S)
    (p : Paint) (h0 : p.val (χ 0) = 2) (h1 : p.val (χ 1) = 3)
    (good : p.val (χ (C y)) = if z then 2 else 3)
    (fail : ¬ (p.val (χ (Table.poleRay z r)) = 1 ↔
               p.val (χ (Table.poleRay z (r + increment z c y))) = 1)) :
    ∃ i j, (compare z c y r i).Obstruction j χ := by
  have m (i : Bool) := missing _ (listed i).2.2.2 (by simpa using (compare z c y r i).aux_in)
    (regular_compare ne h i).aux_varies
  have alt : ∃ i, ¬(p.val (χ (compare z c y r i).x) = 1 ↔
      p.val (χ (compare z c y r i).aux) = 1) := by
    by_contra! all
    apply fail
    have a := all false
    have b := all true
    change p.val (χ (first z c r).x) = 1 ↔ p.val (χ (first z c r).aux) = 1 at a
    change p.val (χ (second z c y r).x) = 1 ↔ p.val (χ (second z c y r).aux) = 1 at b
    rw [common_aux ne] at a
    exact a.trans b.symm
  obtain ⟨i,hi⟩ := alt
  refine ⟨i,obstruction (regular_compare ne h i) hq (listed i) (m i) p h0 h1 ?_ hi⟩
  cases z <;> cases i <;> simp [compare,first,second,endpoint,h0,h1,good]

end PolePair

#print axioms PolePair.obstruction
#print axioms PolePair.comparison
end ConcreteF

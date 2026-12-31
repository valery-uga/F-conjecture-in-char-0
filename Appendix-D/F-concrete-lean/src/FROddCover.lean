import FROddDirect
import FRLastBase
import FRLineRotate

/-!
# Covering an odd Hesse placement by the six events

The ordering theorem from the earlier development is purely finite.
It uses the Hesse line rule only for the placement being tested. An
arbitrary local coloring can violate that rule elsewhere.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Compactness RationalSections.Localization
noncomputable section
namespace ConcreteF.Final.Odd

variable {R : Type*} [CommRing R] [Fintype R]

def smallLine (χ : Coloring R) (x y z : Pt R) (η θ : ℝ) :=
  χ x = 1 ∧ χ y = 2 ∧ χ z = 3 ∧ η ≤ area χ 2 ∧ share χ x (y-x) 2 ≤ θ

def scarce (χ : Coloring R) (x y z : Pt R) (θ : ℝ) :=
  χ x = 1 ∧ χ y = 2 ∧ χ z = 3 ∧ share χ x (y-x) 1 ≤ θ ∧ share χ x (y-x) 2 ≤ θ

def six (X : Hesse → Pt R) (χ : Coloring R) (i j k : Hesse) (d η θ : ℝ) : Prop :=
  smallCase χ (X i) (X j) (X k) d ∨
  duplicate χ (X i) (X j) (X k) d η ∨
  smallLine χ (X i) (X j) (X k) η θ ∨
  scarce χ (X i) (X j) (X k) θ ∨
  firstCase χ (X i) (X j) (X k) (X (partnerAt i j)) θ ∨
  lastCase χ (X i) (X j) (X k) (X (partnerAt i k)) θ η

def namedSix (X : Hesse → Pt R) (χ : Coloring R) (d η θ : ℝ) (n : Naming) :=
  six X (recol n.1 χ) n.2.val.1 n.2.val.2.1 n.2.val.2.2 d η θ

omit [CommRing R] in
theorem recol_area (p : Paint) (χ : Coloring R) (i : Fin 4) :
    area (recol p χ) i = area χ (p.val.symm i) :=
  prob_congr fun _ => p.val.eq_symm_apply.symm

theorem recol_share (p : Paint) (χ : Coloring R) (x u : Pt R) (i : Fin 4) :
    share (recol p χ) x u i = share χ x u (p.val.symm i) :=
  prob_congr fun _ => p.val.eq_symm_apply.symm

theorem ordered {X : Hesse → Pt R} {χ : Coloring R} (η d θ : ℝ) (le : η ≤ d)
    (good : oddGood χ X) :
    ∃ (p : Paint) (i j l : Hesse), general i j l ∧
      let c := recol p χ
      let P := area c
      let L := share c (X i) (X j - X i)
      c (X i) = 1 ∧ c (X j) = 2 ∧
      ((c (X l) = 3 ∧ P 1 ≤ d ∧ P 2 ≤ d ∧ P 3 ≤ d) ∨
       (c (X l) = 1 ∧ P 1 ≤ η ∧ d ≤ P 3) ∨
       (c (X l) = 3 ∧ L 1 ≤ θ ∧ L 2 ≤ θ) ∨
       (c (X l) = 3 ∧ η ≤ P 3 ∧ (η ≤ P 2 ∨ θ ≤ L 2) ∧
        (∃ m, i ≠ m ∧ j ≠ m ∧ ¬general i j m ∧ c (X m) = 0) ∧
        (∃ m, i ≠ m ∧ l ≠ m ∧ ¬general i l m ∧ c (X m) = 0))) := by
  obtain ⟨p,i,j,l,g,h⟩ := order_hesse (χ ∘ X) (area χ)
    (fun i j => share χ (X i) (X j - X i)) η d θ good.1 good.2 le
    (fun i j => share_symm χ (X i) (X j))
  refine ⟨p,i,j,l,g,?_⟩
  simp only [recol_area,recol_share]
  exact h

theorem cover {X : Hesse → Pt R} {χ : Coloring R} {d η : ℝ} (θ : ℝ)
    (le : η ≤ d) (good : oddGood χ X) :
    ∃ n : Naming, namedSix X χ d η θ n := by
  obtain ⟨p,i,j,k,g,hx,hy,cases⟩ := ordered η d θ le good
  refine ⟨(p,⟨(i,j,k),g⟩),?_⟩
  change six X (recol p χ) i j k d η θ
  rcases cases with ⟨z,small⟩ | ⟨z,dup⟩ | ⟨z,both⟩ | ⟨z,large,alt,first,last⟩
  · exact Or.inl ⟨hx,hy,z,small⟩
  · exact Or.inr (Or.inl ⟨hx,hy,z,dup⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,z,both⟩)))
  let L := share (recol p χ) (X i) (X j - X i)
  by_cases high : θ ≤ L 2
  · rcases le_total (L 0) θ with low|hi
    · obtain ⟨m,u,v,col,z0⟩ := first
      have hm := (partner_data _ _ g.1).2.2.2 m u v col
      rw [hm] at z0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,z,z0,low⟩))))
    obtain ⟨m,u,v,col,z0⟩ := last
    have hm := (partner_data _ _ g.2.1).2.2.2 m u v col
    rw [hm] at z0
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hy,z,z0,high,hi,large⟩))))
  exact Or.inr (Or.inr (Or.inl ⟨hx,hy,z,alt.resolve_right high,(not_le.mp high).le⟩))

#print axioms cover
end ConcreteF.Final.Odd

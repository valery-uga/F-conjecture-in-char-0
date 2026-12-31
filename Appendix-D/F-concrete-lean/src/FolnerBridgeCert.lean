import ChartTable
import FolnerSelect

/-!
# Positive nine-label certificates and the two nested lists

Use a triple of height one in each color. For the linear labels in a
frame, height one rules out collinearity. The definition is invariant
under every bounded change of target and affine change of base.
-/

open Finset
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Physical

abbrev Rep (k : Type*) [Field k] := (Fin 3 × Fin 3) → RatFunc k

variable {k : Type*} [Field k]

structure Witness (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (r : Rep k) : Prop where
  mem : ∀ j, r j ∈ B
  color : ∀ j, χ (r j) = j.1.succ
  height : ∀ c, H (univ.image (fun a => r (c,a))) = 1

def Cert (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Prop :=
  ∃ r, Witness B χ r

def chooseRep (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Rep k :=
  if good : Cert B χ then Classical.choose good else fun _ => 0

def horizontal (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Prop :=
  seen {0,1,RatFunc.X} χ ∧ Cert B χ

variable {B B' : Finset (RatFunc k)} {χ χ' : RatFunc k → Fin 4} {r : Rep k}

theorem Cert.chosen (h : Cert B χ) : Witness B χ (chooseRep B χ) := by
  rw [chooseRep,dif_pos h]
  exact Classical.choose_spec h

theorem Witness.mono (h : Witness B χ r) (sub : B ⊆ B') : Witness B' χ r :=
  ⟨fun j => sub (h.mem j),h.color,h.height⟩

theorem Witness.congr (h : Witness B χ r) (same : ∀ j, χ' (r j) = χ (r j)) :
    Witness B χ' r := ⟨h.mem,fun j => (same j).trans (h.color j),h.height⟩

theorem Cert.mono (h : Cert B χ) (sub : B ⊆ B') : Cert B' χ := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.mono sub⟩

theorem horizontal_mono (h : horizontal B χ) (sub : B ⊆ B') : horizontal B' χ :=
  ⟨h.1,h.2.mono sub⟩

theorem Witness.allActive (h : Witness B χ r) : allActive (χ ∘ r) :=
  ⟨⟨(0,0),h.color _⟩,⟨(1,0),h.color _⟩,⟨(2,0),h.color _⟩⟩

theorem Cert.active (h : Cert B χ) :
    (∃ x ∈ B, χ x = 1) ∧ (∃ y ∈ B, χ y = 2) ∧ (∃ z ∈ B, χ z = 3) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨⟨_,hr.mem (0,0),hr.color _⟩,⟨_,hr.mem (1,0),hr.color _⟩,
    ⟨_,hr.mem (2,0),hr.color _⟩⟩

variable {w : k} {d : ℕ} {g : Posn k}

theorem Witness.map (h : Witness B χ r) (hg : small w d g)
    (inc : ∀ x ∈ B, g x ∈ B')
    (matchColor : ∀ j, χ' (g (r j)) = χ (r j)) :
    Witness B' χ' (g ∘ r) where
  mem j := inc _ (h.mem j)
  color j := (matchColor j).trans (h.color j)
  height c := by
    have e := hg.height_image (univ.image (fun a => r (c,a)))
    rw [image_image] at e
    exact e.trans (h.height c)

theorem Cert.map (h : Cert B χ) (hg : small w d g)
    (inc : ∀ x ∈ B, g x ∈ B') (matchColor : ∀ x ∈ B, χ' (g x) = χ x) :
    Cert B' χ' := by
  obtain ⟨r,hr⟩ := h
  exact ⟨_,hr.map hg inc (fun j => matchColor _ (hr.mem j))⟩

theorem Cert.pull (h : Cert B χ) (hg : small w d g) (inc : ∀ x ∈ B, g⁻¹ x ∈ B') :
    Cert B' (χ ∘ g) :=
  h.map hg.inv inc (fun x _ => congrArg χ (g.apply_symm_apply x))

theorem Cert.of_pull (h : Cert B (χ ∘ g)) (hg : small w d g)
    (inc : ∀ x ∈ B, g x ∈ B') : Cert B' χ :=
  h.map hg inc (fun _ _ => rfl)

theorem Cert.moves (h : Cert B χ) (hg : small w d g)
    (inc : ∀ x ∈ B, g x ∈ B')
    (matchColor : ∀ j, χ' (g (chooseRep B χ j)) = χ (chooseRep B χ j)) : Cert B' χ' :=
  ⟨_,h.chosen.map hg inc matchColor⟩

theorem Cert.image (h : Cert B χ) (hg : small w d g) :
    Cert (B.image g) (χ ∘ ⇑(g⁻¹)) :=
  h.map hg (fun _ hi => mem_image_of_mem _ hi) (fun x _ => congrArg χ (g.symm_apply_apply x))

section
variable {T : Table k}

theorem horizontal_mass (test : T.tests w d) (B : Finset (RatFunc k)) :
    mass T.wt (fun i => horizontal B (T.colors i)) ≤ 1 :=
  (mass_mono T.wt_nn (P := fun i => horizontal B (T.colors i))
    (Q := fun i => seen {0,1,RatFunc.X} (T.colors i)) (fun _ h => h.1)).trans_eq
      (((T.law test) _ (opSet_initial _ _)).trans (height_anchor k))

theorem anchor_mass (test : T.tests w d) :
    mass T.wt (fun i => seen {0,1,RatFunc.X} (T.colors i)) = 1 :=
  ((T.law test) _ (opSet_initial _ _)).trans (height_anchor k)

end

#print axioms Cert.pull
#print axioms Cert.moves
#print axioms Cert.image
#print axioms horizontal_mass
end ConcreteF.Physical

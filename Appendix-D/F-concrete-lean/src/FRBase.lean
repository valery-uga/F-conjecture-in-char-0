import MainTheorem

/-!
Finite quotient version of the last estimates. We use real normalized
finite sums, including over the whole local ring in a change of variables.
The coefficients in a mass on colorings are not normalized.
-/

open scoped Classical BigOperators
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

abbrev Pt (R : Type*) := R × R
abbrev Coloring (R : Type*) := Pt R → Fin 4
def flag (P : Prop) : ℝ := if P then 1 else 0
def prob {I : Type*} [Fintype I] (P : I → Prop) : ℝ := 𝔼 i, flag (P i)
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp
theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · simp [flag, hp, h hp]
  exact (show flag P = 0 by simp [flag,hp]).trans_le (flag_nn _)
@[simp] theorem flag_true {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := if_neg h

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [flag,h]

variable {R : Type*} [CommRing R] [Fintype R]

def linePt (x u : Pt R) (s : R) : Pt R := x + s • u
def area (χ : Coloring R) (i : Fin 4) := prob fun x => χ x = i
def share (χ : Coloring R) (x u : Pt R) (i : Fin 4) :=
  prob fun s : R => χ (linePt x u s) = i
def prim (u : Pt R) := IsUnit u.1 ∨ IsUnit u.2
def det2 (u v : Pt R) := u.1*v.2 - u.2*v.1
def basis (u v : Pt R) := IsUnit (det2 u v)
def nonunitRate (R : Type*) [CommRing R] [Fintype R] : ℝ := prob fun s : R => ¬IsUnit s

def bad (χ : Coloring R) (x u v : Pt R) (h : ℝ) :=
  χ x = 1 ∧ h ≤ share χ x u 0 ∧ h ≤ share χ x u 2 ∧
  h ≤ prob (fun i : R => h ≤ share χ x (v+i•u) 0 ∧ h ≤ share χ x (v+i•u) 3)

def star (χ : Coloring R) (x U V : Pt R) (l m r : R) : Prop :=
  χ x = 1 ∧ χ (linePt x U l) = 2 ∧ χ (linePt x U m) = 0 ∧ χ (linePt x U r) = 2 ∧
  χ (linePt x V (1-l)) = 3 ∧ χ (linePt x V (1-m)) = 3 ∧ χ (linePt x V (1-r)) = 0 ∧
  χ (x + (l*m) • U + ((1-l)*(1-m)) • V) = 3

def mass {I : Type*} [Fintype I] (w : I → ℝ) (P : I → Prop) : ℝ :=
  ∑ i, w i * flag (P i)

def allActive {I : Type*} (c : I → Fin 4) :=
  (∃ i, c i = 1) ∧ (∃ j, c j = 2) ∧ (∃ l, c l = 3)

def wgt {I : Type*} [Fintype I] (w : I → ℝ) (f : I → ℝ) := ∑ i, w i * f i

variable {A : Type*} [Fintype A]

/-- The inequalities on the sampling law that enter the counting argument.
For a triple on the first partner the direction is from the first to the
second point. Swap second and third labels to sample the other partner. -/
structure DrawLaw (X : A → Hesse → Pt R) : Prop where
  triple : ∀ (i j k : Hesse), general i j k →
    ∀ f : Pt R → Pt R → Pt R → ℝ, (∀ x y z, 0 ≤ f x y z) →
      (𝔼 a, f (X a i) (X a j) (X a k)) ≤ 2 *
      (𝔼 x : Pt R, 𝔼 y : Pt R, 𝔼 z : Pt R,
        flag (prim (y-x) ∧ basis (y-x) (z-x)) * f x y z)
  partner : ∀ (i j k m : Hesse), general i j k → i ≠ m → j ≠ m → ¬general i j m →
    ∀ f : Pt R → Pt R → Pt R → Pt R → ℝ, (∀ x y z t, 0 ≤ f x y z t) →
      (𝔼 a, f (X a i) (X a j) (X a k) (X a m)) ≤ 4 *
      (𝔼 x : Pt R, 𝔼 y : Pt R, 𝔼 z : Pt R, 𝔼 s : R,
        flag (prim (y-x) ∧ prim (z-x) ∧ basis (y-x) (z-x)) *
          f x y z (linePt x (y-x) s))

end ConcreteF.Final

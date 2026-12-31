import WalkBudget

/-! Simultaneous positive recurrence of the colors at any two specified labels. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)

def returns (χ : R → Fin 4) (M : ℕ) (Q x y : R) :=
  ∃ k, 0 < k ∧ k < M ∧ χ (x+(k:R)*Q) = χ x ∧ χ (y+(k:R)*Q) = χ y

def allowedStep (M w : ℕ) (U : Dom.Pair) :=
  ∀ i < M, Light (jump 3000 w) ((i:ℚ) • U) ∧ Fits (radius w) ((i:ℚ) • U)

theorem Joint.repeat (a : Joint T A s₀ c₀ u r w ν)
    (big : primeP ≤ u) (late : count u ≤ r)
    (ok : allowedStep (count u) w U) (x y : R) :
    mass T.wt (fun i => poleLevel u ≤ atCore T a.f i ∧
      ¬returns (T.colors i) (count u) (project s₀ c₀ U) x y) ≤ 16 * loss u := by
  have hi := big.trans ((jump 500).grows _)
  have ht : 0 < poleLevel u := pos (big.trans (((jump 29).grows _).trans ((jump 200).grows _)))
  let B := fun p : Fin 4 × Fin 4 => fun i : T.Active => T.colors i x = p.1 ∧ T.colors i y = p.2
  let Q := project s₀ c₀ U
  have mv (i) (h : i < count u) : rootNorm T (shift T (trans Q i) a.f - a.f) ≤ 2 * loss r := by
    have v := a.motion (ok i h).1 (ok i h).2
    rw [project_smul,Rat.cast_natCast] at v
    exact v
  let F := fun (p : Fin 4 × Fin 4) i =>
    B p i ∧ poleLevel u ≤ atCore T a.f i ∧ ¬visit T (B p) (count u) Q i
  have bound (p) : mass T.wt (F p) ≤ loss u := directed (primeP_prime.pos.trans_le hi)
    a.finite a.norm ht mv (return_budget big late) (B p)
  refine (mass_mono T.wt_nn ?_).trans ((mass_exists_le T.wt T.wt_nn F).trans
    ((Finset.sum_le_sum fun p _ => bound p).trans_eq ?_))
  · rintro i ⟨seen,no⟩
    refine ⟨(T.colors i x,T.colors i y),⟨rfl,rfl⟩,seen,?_⟩
    rintro ⟨k,pos,lt,j,hj,h⟩
    exact no ⟨k,pos,lt,(h x).trans hj.1,(h y).trans hj.2⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  norm_num

#print axioms Joint.repeat
end ConcreteF.Windows.Arch.Walk


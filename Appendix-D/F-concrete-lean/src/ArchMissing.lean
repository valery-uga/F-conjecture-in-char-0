import ArchOffered

/-! Except on a controlled mass, a rational sample contains the inactive color. -/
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
namespace ConcreteF.Windows.Arch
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

open Invariant
open ConcreteF.TriEnergy.Residual.FixedField (frameSize frame_big)
open JointWindow (UnitVector Across)
variable {f : ↥(sites s) → T.Point → ℝ} {g : R} {l : Fin 2}
variable {L M N : ℕ} {F G : ℕ → T.Point → ℝ}

def candidates (N M : ℕ) :=
  (Finset.range M ×ˢ Finset.range (length N M)).image fun ij => sample N ij.1 ij.2

theorem missing (core : Core T) (big : primeP ≤ s)
    (hn : 0 < N) (hm : 0 < M) (size : length N M+1 ≤ d) (room : d+d+18 ≤ actionDepth)
    (r : Groundˣ) (eq : r.val = (N:Ground)⁻¹)
    (test : oneScalar T A 1 r s (loss s/10^6))
    (cost : 4*loss M ≤ Invariant.drift (frameSize s) ^ 2)
    (on : ∀ i, A i → childAt T x i) :
    mass T.wt (fun i => A i ∧ ¬∃ z ∈ candidates N M, T.colors i (z:R) = 0) ≤ loss s := by
  let U := fun i j => front T (sample N i j)
  let V := fun i j => rear T (sample N i j)
  have f (i j) : UnitVector T (U i j) := front_unit core _
  have g (i j) : UnitVector T (V i j) := rear_unit core _
  have ax (a b : Ground) : Signed.Scales (Row.motion 1) (rowOp a b) := by
    rw [show Row.motion (1:R) = Signed.moveConst by funext z; simp [Row.motion,Signed.moveConst]]
    exact Signed.row_motion _ _
  have left := test _ (ax 0 0) _ (rect_unit hn hm f)
    ((rect_drift hn hm f (fun _ => 0) (fun _ _ => Nat.zero_le _) (front_step hn r eq T)).trans cost)
  have right := test _ (ax (-1) 1) _ (rect_unit hn hm g)
    ((rect_drift hn hm g (tailStep N) (tail_bound hn) (rear_step hn r eq T)).trans cost)
  refine (Pencil.mass_pos T.wt_nn ?_).trans ((mass_or T.wt_nn left right).trans
    (by linarith only [pos big]))
  rintro i positive ⟨e,no⟩
  have high : 1/2 ≤ rectangle T N M U (row T T.core i) + rectangle T N M V (row T T.core i) := by
    refine rect_lower hn hm _ ?_
    intro a ha b hb
    apply either_high core i positive (on i e) ((sample_small hn hm ha hb).mono size) room
    exact fun z => no ⟨_,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩,rfl⟩,z⟩
  have low : (s:ℝ)⁻¹ ≤ 1/4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast ((by decide : 4 ≤ 100).trans (p100 big)))
  rcases le_or_gt (s:ℝ)⁻¹ (rectangle T N M U (row T T.core i)) with a|a
  · exact Or.inl ⟨e,a⟩
  exact Or.inr ⟨e,by linarith only [a,high,low]⟩

#print axioms missing
end ConcreteF.Windows.Arch


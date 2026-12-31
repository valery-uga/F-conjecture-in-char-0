import ObserveChoose

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {J : Type} [Fintype J] {e : ℝ} {s : Schedule N}
variable {C : J → Chart T} {i : ℕ}

namespace Profiles
variable (p : Profiles C s i e)

def restrict {I : Type} [Fintype I] (j : I ↪ J) : Profiles (C ∘ j) s i e := by
  refine ⟨p.lt,fun a => p.r (j a),fun a => p.nn _,?_,fun a => p.p (j a)⟩
  refine le_trans ?_ p.sum
  have le := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun k => p.r k ^ 2) (Finset.subset_univ (Finset.univ.map j))
    (fun _ _ _ => sq_nonneg _)
  rwa [Finset.sum_map] at le

theorem weighted (he : 0 ≤ e) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (x : J → Slot) (u : J → RatFunc Ground) (hu : ∀ j, u j ∈ (C j).tests s i)
    {L : ℝ} (hl : 0 ≤ L) (w : J → (Slot → ℝ) → ℝ) (hw : ∀ j, Lip L (w j))
    (bw : ∀ j y, |weight (T:=T) (w j) (p.p j).freq y| ≤ 1) :
    ∑ j, |read T (C j).f (weight (T:=T) (w j) (p.p j).freq)
      (shift T ((C j).action (u j)) ((C j).indicator (x j))) -
      read T (C j).f (weight (T:=T) (w j) (p.p j).freq) ((p.p j).freq (x j))| ≤
      200*(1+L)*e := by
  refine observation (fun j => (C j).f) (fun j => (C j).finite) norm
    (fun j => (p.p j).q) (fun j => (p.p j).law)
    (fun j a => (C j).action a.val) (fun j => (C j).action (u j))
    (fun j => (C j).indicator (x j)) (fun j => (C j).ind_bound _) w hl hw
    (fun j => (p.p j).freq) (by norm_num [Slot]) bw p.r p.nn he p.sum ?_
  intro j g test
  rcases test with rfl|⟨a,rfl⟩
  · exact ⟨(p.p j).drift p.lt (hu j),(p.p j).freq_drift p.lt (hu j)⟩
  have h : a.val ∈ (C j).tests s i := s.ladder.sub p.lt a.property
  exact ⟨(p.p j).drift p.lt h,(p.p j).freq_drift p.lt h⟩

#print axioms weighted
end Profiles
end ConcreteF.Windows.Observe

import ObserveWeighted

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
variable {n : ℕ} [Fintype A]

theorem measured (he : 0 ≤ e) (one : e ≤ 1) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (hm : m ≤ s.B (i+1)) (hn : n ≤ s.B (i+1))
    (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    {μ : A → ℝ} (law : IsLaw μ) {D : ℝ} (limit : ∀ a, μ a ≤ D) (hd : 0 ≤ D)
    (x : J → Slot) (l : J → A → RatFunc Ground)
    (small : ∀ j a, l j a ∈ (C j).tests s i)
    (general : ∀ j a b, a ≠ b →
      General (C j).linear (C j).starred (s.request i) (l j b - l j a)) :
    familyNorm T (fun _ => 1)
      ((fun j => (C j).f * avgShift T μ (fun a => (C j).action (l j a)) ((C j).indicator (x j))) -
        (fun j => (C j).f * (p.p j).freq (x j))) ≤ Real.sqrt D + 7 * Real.sqrt e := by
  have supp (j) (a : ↥((C j).support s i)) : a.val ∈ (C j).tests s i :=
    s.ladder.sub p.lt a.property
  refine empirical law limit hd he one p.nn p.sum (fun j => (p.p j).q)
    (fun j => (p.p j).law) (fun _ a => a.val) (fun j => (C j).g)
    (fun j => (C j).x (x j).1) (fun j => (x j).2) l (fun j => (C j).f)
    (fun j => (C j).finite) norm (fun j a => (p.p j).drift p.lt (supp j a))
    (fun j a => (p.p j).drift p.lt (small j a))
    (fun j a => (p.p j).stable _ (supp j a) (x j))
    (fun j a => (p.p j).stable _ (small j a) (x j)) ?_
  intro j a b ne
  obtain ⟨hg,hv,anc⟩ := (p.p j).motion.2 i p.lt
  exact ⟨m,n,(p.p j).motion.1.trial p.lt hg hv hm hn samples powers
    (anc _) (general j a b ne) (fun y hy => (p.p j).stable y hy (x j))⟩

#print axioms measured
end Profiles
end ConcreteF.Windows.Observe

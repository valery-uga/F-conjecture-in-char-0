import RayLawPush

/-!
# Finite scalar laws for the two-ray estimate

All atoms are nonzero. The affine test compares averages on the whole
field, allowing some images of a nonzero atom to be zero.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.RayLaw

variable {k : Type*} [Field k] {u : ℕ}

theorem affine [CharZero k] (w : k) (hu : 100 ≤ u) :
    ∃ (S : Finset kˣ) (q : ↥S → ℝ), IsLaw q ∧
      (∀ s : ↥S, RatFunc.C (s.val:k) ∈ opSet w (E (E u))) ∧
      (∀ s, q s ≤ (u:ℝ)⁻¹) ∧
      ∀ r d : k, r ≠ 0 → RatFunc.C r ∈ opSet w u → RatFunc.C d ∈ opSet w u →
        ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
        |wgt q (fun s => f (r*(s.val:k)+d)) - wgt q (fun s => f (s.val:k))| ≤ (u:ℝ)⁻¹ := by
  obtain ⟨S,q,law,dep,atom,stable⟩ :=
    encoded w hu (fun x hx => Units.mk0 x hx) (fun x : kˣ => (x:k)) (fun _ _ => rfl)
  exact ⟨S,q,law,fun s => (dep s).2,atom,stable⟩

namespace Law

theorem affine [CharZero k] (w : k) (hu : 100 ≤ u) :
    ∃ L : Law k,
      (∀ s ∈ L.support, RatFunc.C s ∈ opSet w (E (E u))) ∧
      (∀ s, L.p s ≤ (u:ℝ)⁻¹) ∧
      ∀ r d : k, r ≠ 0 → RatFunc.C r ∈ opSet w u → RatFunc.C d ∈ opSet w u →
        ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
        |L.avg (fun s => f (r*s+d)) - L.avg f| ≤ (u:ℝ)⁻¹ := by
  obtain ⟨S,q,law,dep,atom,stable⟩ :=
    encoded w hu (fun x _ => x) id (fun _ _ => rfl)
  exact ⟨⟨S,q,law,fun x hx => (dep ⟨x,hx⟩).1⟩,
    fun x hx => (dep ⟨x,hx⟩).2,atom,stable⟩

theorem multiplicative (w : k) (hu : 100 ≤ u) :
    ∃ L : Law k,
      (∀ s ∈ L.support, RatFunc.C s ∈ opSet w (height u)) ∧
      ∀ r : k, r ≠ 0 → RatFunc.C r ∈ opSet w u →
        ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
        |L.avg (fun s => f (r*s)) - L.avg f| ≤ (2*(u:ℝ))⁻¹ := by
  obtain ⟨A,live,da,err⟩ := RayLaw.multiplicative w hu
  have n : Nonempty ↥A := live.to_subtype
  obtain ⟨S,q,law,image,_,av⟩ := compress (fun i : ↥A => (i.val:k))
  have valid (s : k) (hs : s ∈ S) : s ≠ 0 ∧ RatFunc.C s ∈ opSet w (height u) := by
    obtain ⟨i,hi⟩ := image ⟨s,hs⟩
    change (i.val:k) = s at hi
    rw [← hi]
    exact ⟨i.val.ne_zero,da i.val i.property⟩
  let L : Law k := ⟨S,q,law,fun s hs => (valid s hs).1⟩
  have eq (f : k → ℝ) : L.avg f = 𝔼 a ∈ A, f (a:k) :=
    (av f).trans (subtype_avg A (fun a => f (a:k)))
  refine ⟨L,fun s hs => (valid s hs).2,?_⟩
  intro r hr dep f hf
  rw [eq,eq]
  exact err (Units.mk0 r hr) dep (fun a => f (a:k)) (fun _ => hf _)

theorem atom (L : Law k) {t : ℝ} (ht : 0 ≤ t) (bound : ∀ i, L.p i ≤ t) (x : k) :
    L.avg (fun y => flag (y = x)) ≤ t := by
  unfold avg wgt
  by_cases hx : x ∈ L.support
  · let i : ↥L.support := ⟨x,hx⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · change L.p i * flag (i.val = x) ≤ t
      rw [flag_true (show i.val = x from rfl),mul_one]
      exact bound _
    intro j _ ne
    change L.p j * flag (j.val = x) = 0
    rw [flag_false (show j.val ≠ x from fun e => ne (Subtype.ext e)),mul_zero]
  have ne (j : ↥L.support) : j.val ≠ x := fun e => hx (e ▸ j.property)
  simpa only [flag_false (ne _),mul_zero,Finset.sum_const_zero] using ht

#print axioms affine
#print axioms multiplicative
end Law

#print axioms affine
end ConcreteF.RayLaw

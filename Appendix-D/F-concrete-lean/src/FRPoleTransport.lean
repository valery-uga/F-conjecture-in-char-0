import FRPoleSparse
import CRTQuotient

/-!
# Sparse colors on the simultaneous list of constants

The domain A indexes the simultaneous lifts of all CRT tuples. Each
coordinate is a surjective ring homomorphism. The ratio list is indexed
by triples in A. The numerator may coincide with either endpoint.
Triples with nonunit denominator are ignored by the local predicate.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.PoleData

variable {A : Type*} [CommRing A]
variable {R : Type*} [CommRing R]

def unitGate (π : A →+* R) (p : A × A) := IsUnit (π p.2 - π p.1)
def quotientAt (π : A →+* R) (a b t : A) : R :=
  Ring.inverse (π b - π a) * (π t - π a)
def residueRatio (π : A →+* R) (y : A × A × A) :=
  quotientAt π y.1 y.2.1 y.2.2

variable [Fintype A] [Fintype R]

theorem unitGate_prob (π : A →+* R) (surj : Function.Surjective π) :
    prob (unitGate π) = 1 - nonunitRate R := by
  have eq (a : A) : prob (fun b => unitGate π (a,b)) = prob (@IsUnit R _) := by
    refine Eq.trans (CRT.prob_surjective π surj (fun r => IsUnit (r - π a))) ?_
    exact Fintype.expect_equiv (Equiv.subRight (π a)) _ _ (fun _ => rfl)
  rw [prob_prod]
  simp only [eq,Fintype.expect_const,nonunitRate,prob_not]
  ring

theorem quotientAt_prob (π : A →+* R) (surj : Function.Surjective π) (a b : A)
    (h : IsUnit (π b - π a)) (T : R → Prop) :
    prob (fun t => T (quotientAt π a b t)) = prob T := by
  let f (s : R) := Ring.inverse (π b - π a) * (s - π a)
  have hf : Function.Injective f := by
    intro i j hij
    exact sub_left_injective (h.ringInverse.mul_left_cancel hij)
  exact (CRT.prob_surjective π surj (fun r => T (f r))).trans
    (expect_eq_of_injective f hf (fun r => flag (T r)))

section Field
variable {k : Type*} [Field k]

def ratioAt (u : A → k) (y : A × A × A) : k :=
  (u y.2.2 - u y.1) / (u y.2.1 - u y.1)

/-- X=0 corresponds to the opposite color D at 1.
X=1 corresponds to the opposite color C at 0. -/
def goodRatio (π : A →+* R) (u : A → k) (χ : k → Fin 4)
    (z : Bool) (y : A × A × A) : Prop :=
  IsUnit (π y.2.1 - π y.1) ∧ χ (ratioAt u y) = if z then 2 else 3

theorem moved_fraction (π : A →+* R) (surj : Function.Surjective π)
    (u : A → k) (χ : k → Fin 4) (a b : A) (h : IsUnit (π b - π a))
    (Y : A → Fin 4) (cov : ∀ t, Y t = χ ((u t-u a)/(u b-u a)))
    {θ : ℝ} (low : lowColors (residueRatio π) (goodRatio π u χ) θ) (z : Bool) :
    prob (fun t => Y t = if z then 2 else 3) ≤ θ := by
  refine le_trans ?_ (low z).le
  rw [← quotientAt_prob π surj a b h]
  apply prob_mono
  intro t ht
  exact ⟨(a,b,t),⟨h, (cov t).symm.trans ht⟩,rfl⟩

variable {V I U : Type*} [Fintype V] [Fintype I] [Fintype U]

/-- The geometric input transports all eligible slices by one injection.
Only the reading of constant labels, the outsider and two named endpoints
are needed. The growth factor of the enlarged core enters in samples. -/
theorem sparse_transport (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (W : U → ℝ)
    (hW : ∀ i, 0 ≤ W i) (S : V → I → Prop)
    (disj : ∀ i v v', S v i → S v' i → v = v')
    (R : V → Type*) [∀ v, CommRing (R v)] [∀ v, Nontrivial (R v)]
    [∀ v, Fintype (R v)] (π : ∀ v, A →+* R v)
    (surj : ∀ v, Function.Surjective (π v))
    (rare : ∀ v, nonunitRate (R v) ≤ 1/2)
    (u : A → k) (χ : I → k → Fin 4) (Y : U → A → Fin 4) (T : U → Prop)
    {N : ℕ} (n : 0 < N) {θ : ℝ} (ht : θ ≤ 1 / (N:ℝ))
    (move : ∀ a b : A, a ≠ b → ∃ e : I → U, Function.Injective e ∧
       (∀ i, w i ≤ W (e i)) ∧ ∀ i v, IsUnit (π v b - π v a) → S v i →
         Y (e i) a = 2 ∧ Y (e i) b = 3 ∧ T (e i) ∧
         ∀ t, Y (e i) t = χ i ((u t-u a)/(u b-u a)))
    (samples : ∀ x y : Fin N → A,
      mass W (fun i => hit (fun t => Y i t = 2) x ∧ hit (fun t => Y i t = 3) y ∧
        T i) ≤ 4 * (N:ℝ)) :
    (∑ v, mass w (fun i => S v i ∧ lowColors (residueRatio (π v))
      (goodRatio (π v) u (χ i)) θ)) ≤ 32 / (N:ℝ) := by
  let E (v : V) (i : I) := S v i ∧
    lowColors (residueRatio (π v)) (goodRatio (π v) u (χ i)) θ
  have gate (v : V) : 1/2 ≤ prob (unitGate (π v)) := by
    rw [unitGate_prob _ (surj v)]
    linarith [rare v]
  apply sparse_bound w hw W hW E (fun i v v' a b => disj i v v' a.1 b.1)
    (fun v => unitGate (π v)) gate (fun i t => Y i t = 2) (fun i t => Y i t = 3)
    T n ht _ samples
  rintro ⟨a,b⟩ ⟨v,hv⟩
  have ne : a ≠ b := by
    intro e
    subst b
    exact (show IsUnit (π v a - π v a) from hv).ne_zero (sub_self _)
  obtain ⟨e,inj,le,cov⟩ := move a b ne
  refine ⟨e,inj,le,?_⟩
  rintro i j g ⟨s,low⟩
  obtain ⟨c,d,t,eq⟩ := cov i j g s
  have m := moved_fraction (π j) (surj j) u (χ i) a b g (Y (e i)) eq low
  exact ⟨m true,m false,c,d,t⟩

end Field

#print axioms unitGate_prob
#print axioms quotientAt_prob
#print axioms moved_fraction
#print axioms sparse_transport
end ConcreteF.Final.PoleData

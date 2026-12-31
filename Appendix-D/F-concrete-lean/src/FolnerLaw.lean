import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform word laws for small left translations

All estimates use integers, clearing the sample size and the prescribed
denominator D. We allow repetitions among the samples. The one-sided
probability estimate for every test is enough to choose a level set later.
-/
open Finset
open scoped Classical
noncomputable section
namespace ConcreteF.Motions

structure Law (G : Type*) where
  I : Type
  fint : Fintype I
  live : Nonempty I
  draw : I → G

attribute [instance] Law.fint Law.live

namespace Law
variable {G : Type*} [Group G]

def prod (A B : Law G) : Law G where
  I := A.I × B.I
  fint := inferInstanceAs (Fintype (A.I × B.I))
  live := inferInstanceAs (Nonempty (A.I × B.I))
  draw i := A.draw i.1 * B.draw i.2

def Near (A : Law G) (D e : ℕ) (g : G) : Prop :=
  ∀ r : G → ℕ, (∀ x, r x ≤ 1) →
    D * (∑ i, r (g * A.draw i)) ≤ D * (∑ i, r (A.draw i)) + A.fint.card * e

theorem near_one (A : Law G) (D : ℕ) : A.Near D 0 1 := by
  intro r _
  simp

theorem prod_near {A B : Law G} {D e f : ℕ} {g q : G}
    (hA : A.Near D e q)
    (hB : ∀ i, ∃ k, g * A.draw i = (q * A.draw i) * k ∧ B.Near D f k) :
    (A.prod B).Near D (e+f) g := by
  intro r hr
  have hs : D * (∑ i, ∑ j, r (g * (A.draw i * B.draw j))) ≤
      D * (∑ i, ∑ j, r ((q * A.draw i) * B.draw j)) +
        A.fint.card * (B.fint.card * f) := by
    simpa only [mul_sum,sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_assoc] using
      (Finset.sum_le_sum (s := univ) (f := fun i =>
          D * (∑ j, r (g * (A.draw i * B.draw j))))
        (g := fun i => D * (∑ j, r ((q * A.draw i) * B.draw j)) + B.fint.card * f)
        (fun i _ => by
          obtain ⟨k, eq, hk⟩ := hB i
          simpa only [← mul_assoc,eq] using hk (fun x => r ((q * A.draw i) * x)) (fun _ => hr _)))
  have ht : D * (∑ i, ∑ j, r ((q * A.draw i) * B.draw j)) ≤
      D * (∑ i, ∑ j, r (A.draw i * B.draw j)) +
        B.fint.card * (A.fint.card * e) := by
    rw [sum_comm, sum_comm (f := fun (i : A.I) (j : B.I) => r (A.draw i * B.draw j))]
    simpa only [mul_sum,sum_const,card_univ,smul_eq_mul,sum_add_distrib] using
      (Finset.sum_le_sum (s := univ) (fun j _ =>
        hA (fun x => r (x * B.draw j)) (fun _ => hr _)))
  change D * (∑ i : A.I × B.I, r (g * (A.draw i.1 * B.draw i.2))) ≤
      D * (∑ i : A.I × B.I, r (A.draw i.1 * B.draw i.2)) + Fintype.card (A.I × B.I)*(e+f)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.card_prod]
  exact hs.trans ((Nat.add_le_add_right ht _).trans_eq (by ring))

def powers (a : G) {D : ℕ} (hd : 0 < D) : Law G where
  I := Fin D
  fint := inferInstance
  live := ⟨⟨0,hd⟩⟩
  draw i := a^i.val

theorem powers_near (a : G) {D : ℕ} (hd : 0 < D) : (powers a hd).Near D 1 a := by
  intro r hr
  have h := (sum_range_succ' (fun i => r (a^i)) D).symm.trans
    (sum_range_succ (fun i => r (a^i)) D)
  have b := hr (a^D)
  change D * (∑ i : Fin D, r (a * a^i.val)) ≤
      D * (∑ i : Fin D, r (a^i.val)) + Fintype.card (Fin D) * 1
  rw [Fintype.card_fin,← Nat.mul_add,Fin.sum_univ_eq_sum_range (fun i => r (a^i)),
    Fin.sum_univ_eq_sum_range (fun i => r (a*a^i))]
  simp only [pow_succ'] at h
  exact Nat.mul_le_mul_left _ (by omega)

/-- Appending an independent sample preserves every earlier left estimate. -/
theorem prod_near_left {A B : Law G} {D e : ℕ} {g : G} (h : A.Near D e g) :
    (A.prod B).Near D e g :=
  prod_near (f := 0) h (fun _ => ⟨1,(mul_one _).symm,near_one _ _⟩)

theorem prod_near_right {A B : Law G} {D e : ℕ} {g : G}
    (h : B.Near D e g) (hc : ∀ i, Commute g (A.draw i)) :
    (A.prod B).Near D e g := by
  simpa only [zero_add] using prod_near (g := g) (f := e) (B := B)
    (near_one A D) (fun i => ⟨g,by rw [one_mul,(hc i).eq],h⟩)

def unit (G : Type*) [Group G] : Law G where
  I := Unit
  fint := inferInstance
  live := inferInstance
  draw _ := 1

/-- A sample for any finite subset of an abelian family. Each sample can be
built using no more than D times the cardinality of the given set of generators.
The predicate U records membership in the family. The filtration W records a
separate additive bound on the cost of forming an expression. -/
theorem abelian {U : G → Prop} {W : ℕ → G → Prop} {d D : ℕ} (hD : 0 < D)
    (u₁ : U 1) (um : ∀ {g h}, U g → U h → U (g*h))
    (comm : ∀ {g h}, U g → U h → Commute g h)
    (w₁ : W 0 1)
    (mono : ∀ {m n g}, m ≤ n → W m g → W n g)
    (mult : ∀ {m g h}, W m g → W d h → W (m+(d+4)) (g*h))
    (S : Finset G) (us : ∀ s ∈ S, U s) (ws : ∀ s ∈ S, W d s) :
    ∃ A : Law G, (∀ i, U (A.draw i) ∧ W (S.card * D * (d+4)) (A.draw i)) ∧
      ∀ g ∈ S, A.Near D 1 g := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨unit G, fun _ => ⟨u₁,mono (Nat.zero_le _) w₁⟩,?_⟩
    simp
  | @insert a S ha ih =>
    obtain ⟨A,hA,hn⟩ := ih (fun s hs => us s (mem_insert_of_mem hs))
      (fun s hs => ws s (mem_insert_of_mem hs))
    have ua := us a (mem_insert_self _ _)
    have wa := ws a (mem_insert_self _ _)
    refine ⟨A.prod (powers a hD),?_,?_⟩
    · rintro ⟨i,j⟩
      have times (n : ℕ) : U (A.draw i * a^n) ∧ W ((S.card * D+n) * (d+4)) (A.draw i * a^n) := by
        induction n with
        | zero => simpa only [pow_zero,mul_one,add_zero] using hA i
        | succ n ih =>
          rw [pow_succ,← mul_assoc,← Nat.add_assoc, Nat.add_mul (_+n),one_mul]
          exact ⟨um ih.1 ua, mult ih.2 wa⟩
      have h := times j.val
      refine ⟨h.1, mono (Nat.mul_le_mul_right _ ?_) h.2⟩
      rw [card_insert_of_notMem ha,Nat.add_mul,one_mul]
      exact Nat.add_le_add_left j.isLt.le _
    · intro g hg
      rcases mem_insert.mp hg with he|hp
      · subst g
        exact prod_near_right (powers_near a hD) (fun i => comm ua (hA i).1)
      · exact prod_near_left (hn g hp)

end Law
end ConcreteF.Motions

import FolnerLevels
import FolnerSplit

/-!
# A quantitative Følner set in the arithmetic closure of the polynomial marks

For the entire list of transformations whose parameters have depth at most
d, a law with four independent factors uses samples of depth at most E(d).
An integer level of this law simultaneously controls all outgoing boundaries.
Both the list of transformations and the list of sample points are bounded
before any F-decomposition is considered.
-/

open Finset
open scoped Classical
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Motions

namespace Split

def stepBound (d : ℕ) : ℕ := P (P d)

def cost : ℕ → ℕ → ℕ
  | 0,d => d
  | n+1,d => stepBound (cost n (stepBound d))

theorem step_ge (d : ℕ) : d ≤ stepBound d :=
  (P.grows _).trans (P.grows _)

theorem cost_ge (n d : ℕ) : d ≤ cost n d := by
  induction n generalizing d with
  | zero => exact le_rfl
  | succ n ih => exact (step_ge _).trans ((ih _).trans (step_ge _))

theorem power_le (d : ℕ) : d^20 ≤ P d :=
  Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)

theorem step_power {d : ℕ} (hd : 100 ≤ d) : 100 * (P d)^6 ≤ stepBound d := by
  have h := hd.trans (P.grows d)
  calc
    _ ≤ P d * (P d)^6 := Nat.mul_le_mul_right _ h
    _ = (P d)^7 := by ring
    _ ≤ (P d)^20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := power_le _

theorem step_correction {d : ℕ} (hd : 100 ≤ d) :
    d+(P d)^6+4+(d+(P d)^6+4)+8+(d+(P d)^6+4)+4 ≤ stepBound d := by
  have h := (P.grows d).trans (Nat.le_self_pow (show 6 ≠ 0 by decide) _)
  have t := step_power hd
  omega

theorem step_product {t d : ℕ} (hd : 100 ≤ d) (ht : stepBound d ≤ t) :
    (P d)^6 + t + 4 ≤ stepBound t := by
  have h := step_ge d
  have tt := hd.trans (h.trans ht)
  have ht' := (P.grows t).trans (Nat.le_self_pow (show 6 ≠ 0 by decide) _)
  have f := step_power hd
  have q := step_power tt
  omega

theorem final_bound {d : ℕ} (hd : 100 ≤ d) : cost 4 d ≤ E d := by
  have h : 16 ≤ d^d :=
    (show 16 ≤ d by omega).trans (Nat.le_self_pow (by omega) _)
  have f : cost 4 d = ExplicitCurve.repeatFn P.eval 16 d := by
    simp only [cost,stepBound,ExplicitCurve.repeatFn]
  rw [f]
  exact ExplicitCurve.repeat_size P P (ExplicitCurve.srefl _) h le_rfl

variable {k : Type*} [Field k]
local notation "G" => Equiv.Perm (RatFunc k)

/-- The outgoing probability error obtained is at most n/D. The common
denominator D can be held fixed when iterating this construction. -/
def Build (w : k) (U : G → Prop) (n : ℕ) : Prop :=
  ∀ {d D : ℕ}, 100 ≤ d → 0 < D → D ≤ (P d)^3 →
    ∃ A : Law G, (∀ i, small w (cost n d) (A.draw i)) ∧
      ∀ g, U g → small w d g → A.Near D n g

variable {w : k} {n d D : ℕ} {A U B : Equiv.Perm (RatFunc k) → Prop}

theorem abelian_law (w : k) (hU : Abelian U) (hd : 100 ≤ d) (hD : 0 < D)
    (hbound : D ≤ (P d)^3) :
    ∃ Q : Law G, (∀ i, U (Q.draw i) ∧ small w ((P d)^6) (Q.draw i)) ∧
      ∀ g, U g → small w d g → Q.Near D 1 g := by
  let S := (pool w d).filter U
  have ab := Law.abelian (d := d) (W := small w) hD hU.one hU.mul hU.comm
    (small.one _ _) (fun l hg => hg.mono l)
    (fun hg hh => (hg.mul hh).mono (by omega)) S
    (fun _ hs => (mem_filter.mp hs).2)
    (fun _ hs => mem_pool.mp (mem_filter.mp hs).1)
  obtain ⟨Q,q,t⟩ := ab
  have size : S.card ≤ P d :=
    (card_filter_le _ _).trans (pool_card w hd)
  have hp := P.grows d
  have extra : d+4 ≤ (P d)^2 := by
    have m : 2 * P d ≤ P d * P d := Nat.mul_le_mul_right _ (by omega)
    rw [sq]; omega
  have c : S.card * D * (d+4) ≤ (P d)^6 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul size hbound) extra).trans_eq ?_
    ring
  exact ⟨Q,fun i => ⟨(q i).1,(q i).2.mono c⟩,
    fun _ u s => t _ (mem_filter.mpr ⟨mem_pool.mpr s,u⟩)⟩

theorem first (w : k) : Build w translations 1 := by
  intro d D hd hD hbound
  obtain ⟨Q,q,t⟩ := abelian_law w translations_abelian hd hD hbound
  have h : (P d)^6 ≤ cost 1 d := by
    have z : (P d)^6 ≤ stepBound d := by have := step_power hd; omega
    exact z.trans (step_ge _)
  exact ⟨Q,fun i => (q i).2.mono h,t⟩

theorem extend (hU : Abelian U) (s : Step w A U B) (h : Build w B n) :
    Build w A (n+1) := by
  intro d D hd hD hbound
  obtain ⟨Q,q,t⟩ := abelian_law w hU hd hD hbound
  have inc := step_ge d
  obtain ⟨R,r,m⟩ := h (hd.trans inc) hD (hbound.trans (Nat.pow_le_pow_left (P.mono inc) _))
  refine ⟨Q.prod R,?_,?_⟩
  · rintro ⟨i,j⟩
    exact ((q i).2.mul (r j)).mono (step_product hd (cost_ge _ _))
  · intro g gA gc
    obtain ⟨a,ha,sa,eq⟩ := s gA gc
    rw [Nat.add_comm n 1]
    refine Law.prod_near (t _ ha sa) (fun i => ?_)
    obtain ⟨k,hk,hkg⟩ := eq (Q.draw i) (q i).1
    refine ⟨k,hkg,m k hk ?_⟩
    have ks := ((sa.mul (q i).2).inv.mul (gc.mul (q i).2)).mono (step_correction hd)
    rwa [hkg,inv_mul_cancel_left] at ks

theorem all (w : k) : Build w (fun _ => True) 4 :=
  extend dilations_abelian (dilations_step w) <|
  extend shifts_abelian (shifts_step w) <|
  extend scales_abelian (scales_step w) (first w)

end Split

variable {k : Type*} [Field k]
local notation "G" => Equiv.Perm (RatFunc k)

/-- The sum of the outgoing boundary sizes over all requested translates
is at most one d-th of the size of F. Every sample has depth at most E(d). -/
theorem folner (w : k) {d : ℕ} (hd : 100 ≤ d) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ g ∈ F, small w (E d) g) ∧
      d * (∑ g ∈ pool w d, (F.filter fun x => g*x ∉ F).card) ≤ F.card := by
  let D := d * P d * 4
  have hP := P.grows d
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by decide)
  have bound : D ≤ (P d)^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right (P d) hP) (show 4 ≤ P d by omega)).trans_eq
      (by ring)
  obtain ⟨A,a,g⟩ := Split.all w hd hD bound
  have test (r) (hr : r ∈ pool w d) : A.Near D 4 r := g _ trivial (mem_pool.mp hr)
  have hsize : d * (pool w d).card * 4 ≤ D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pool_card w hd))
  obtain ⟨F,live,f,good⟩ := Law.choose_level (pool w d) test hsize hD
  refine ⟨F,live,?_,good⟩
  intro x hx
  obtain ⟨i,rfl⟩ := f x hx
  exact (a i).mono (Split.final_bound hd)

theorem folner_expand (w : k) {d : ℕ} (hd : 100 ≤ d) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ g ∈ F, small w (E d) g) ∧
      d * (∑ g ∈ pool w d, (F.filter fun x => g*x ∉ F).card) ≤ F.card ∧
      d * ((pool w d).image₂ (·*·) F).card ≤ (d+1) * F.card := by
  obtain ⟨F,b,c,h⟩ := folner w hd
  exact ⟨F,b,c,h,expand h⟩

#print axioms folner
#print axioms folner_expand
end ConcreteF.Motions

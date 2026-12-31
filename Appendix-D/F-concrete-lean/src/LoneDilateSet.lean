import TwoCenterDefs
import Folner

/-!
# Uniform averages of dilations at a fixed center

A level set of the law of a product of independent powers suffices.
All the requested ratios act with small outgoing boundary on this one set.
The allowance for two applications of a dilation and one inversion fits
inside a single application of E.
-/
open Finset
open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.Motions
noncomputable section
namespace ConcreteF.TwoCenter.Star

variable {k : Type*} [Field k] {u : ℕ}

def cost (u : ℕ) := (P (u+2))^6

theorem room (hu : 100 ≤ u) : 3*cost u + u + 16 ≤ E u := by
  have lower : u+2 ≤ P u := by
    have hu' : u ≤ u^20 := Nat.le_self_pow (by decide) _
    have a : u^20 < 2^(u^20) := Nat.lt_two_pow_self
    have b : 2^(u^20) < 2^(2^(u^20)) := Nat.lt_two_pow_self
    exact (show u+2 ≤ 2^(2^(u^20)) by omega).trans Nat.lt_two_pow_self.le
  have c : u+2 ≤ cost u :=
    (P.grows _).trans (Nat.le_self_pow (by decide) _)
  have s : 100*cost u ≤ P (P (u+2)) := Split.step_power (by omega)
  have e : 3 ≤ u^u := (show 3 ≤ u by omega).trans
    (Nat.le_self_pow (show u ≠ 0 by omega) _)
  have index : P (P (P u)) ≤ E u :=
    ExplicitCurve.repeat_size P P (ExplicitCurve.srefl _) e (le_refl u)
  exact (show 3*cost u + u + 16 ≤ 100*cost u by omega).trans
    (s.trans ((P.mono (P.mono lower)).trans index))

def centered (x : RatFunc k) (g : Posn k) := ∃ r : kˣ, dilation x r = g

theorem commutative (x : RatFunc k) : Split.Abelian (centered x) where
  one := ⟨1,dilation_one x⟩
  mul := by
    rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
    exact ⟨r*s,dilation_mul x r s⟩
  comm := by
    rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
    exact show dilation x r * dilation x s = dilation x s * dilation x r by
      rw [← dilation_mul,← dilation_mul,mul_comm r s]

theorem centered.inv {x : RatFunc k} {g : Posn k} (h : centered x g) :
    centered x g⁻¹ := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r⁻¹,map_inv (dilHom x) r⟩

theorem centered.fix {x : RatFunc k} {g : Posn k} (h : centered x g) : g x = x := by
  obtain ⟨r,rfl⟩ := h
  simp [dilation_apply]

theorem choose (w : k) (hu : 100 ≤ u) {x : RatFunc k} (hx : x ∈ opSet w u) :
    ∃ F : Finset (Posn k), F.Nonempty ∧
      (∀ g ∈ F, centered x g ∧ small w (cost u) g) ∧
      ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w u →
        (2*u)*excess F (dilation x r) ≤ F.card := by
  let S := (pool w (u+2)).filter (centered x)
  let D := 2*u*P (u+2)
  have hp := P.grows (u+2)
  have pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have bound : D ≤ (P (u+2))^3 := by
    refine (Nat.mul_le_mul_right (P (u+2)) (Nat.mul_le_mul
      (show 2 ≤ P (u+2) by omega) (show u ≤ P (u+2) by omega))).trans_eq ?_
    ring
  have cnt : S.card ≤ P (u+2) :=
    (card_filter_le _ _).trans (pool_card w (by omega))
  obtain ⟨Q,entry,near⟩ := Split.abelian_law w (commutative x)
    (show 100 ≤ u+2 by omega) pos bound
  have req (g) (hg : g ∈ S) : Q.Near D 1 g :=
    near _ (mem_filter.mp hg).2 (mem_pool.mp (mem_filter.mp hg).1)
  have budget : 2*u*S.card*1 ≤ D := by
    rw [mul_one]
    exact Nat.mul_le_mul_left _ cnt
  obtain ⟨F,hF,sub,err⟩ := Law.choose_level S req budget pos
  refine ⟨F,hF,?_,?_⟩
  · intro g hg
    obtain ⟨i,rfl⟩ := sub _ hg
    exact entry i
  intro r hr
  have mem : dilation x r ∈ S :=
    mem_filter.mpr ⟨mem_pool.mpr (dilation_small hx hr),r,rfl⟩
  exact (Nat.mul_le_mul_left _ (single_le_sum (f := excess F)
    (fun _ _ => Nat.zero_le _) mem)).trans err

#print axioms room
#print axioms choose
end ConcreteF.TwoCenter.Star

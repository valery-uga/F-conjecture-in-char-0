import FRDraw
import FROddDefs

/-!
# The same experiment over all selected places

For a tuple of independently uniform retained matrices the marginal at
each place is precisely its uniform matrix law. This gives simultaneous
inputs to the odd-mass estimate and the finite pole count.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

variable {V : Type*}

/-- The marginal of the uniform product on finite nonempty factors. -/
theorem expect_coordinate [Fintype V] [DecidableEq V] (B : V → Type*) [∀ v, Fintype (B v)]
    (nb : ∀ v, Nonempty (B v)) (v : V) (f : B v → ℝ) :
    (𝔼 a : ∀ u, B u, f (a v)) = 𝔼 m, f m := by
  let C := ∀ u : {u : V // u ≠ v}, B u.val
  have : Nonempty C := ⟨fun u => Classical.choice (nb u.val)⟩
  calc
    _ = 𝔼 p : B v × C, f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt v B) _ _ (fun _ => rfl)
    _ = _ := by rw [expect_prod]; simp only [Fintype.expect_const]

variable {R Z : V → Type*} [∀ v, CommRing (R v)] [∀ v, CommRing (Z v)]
variable {ζ : ∀ v, R v}

abbrev JointDraw (ζ : ∀ v, R v) := ∀ v, DrawMatrices (ζ v)

def jointPt (ζ : ∀ v, R v) (v : V) (a : JointDraw ζ) : Hesse → Pt (R v) :=
  drawPt (ζ v) (a v).val

def poleTest (ζ : ∀ v, R v) (π : ∀ v, R v →+* Z v) (v : V) (t : TripleIndex)
    (a : JointDraw ζ) (b : Z v) : Prop :=
  π v (poleAt (jointPt ζ v a t.val.1) (jointPt ζ v a t.val.2.1) (jointPt ζ v a t.val.2.2)) = b

theorem joint_slopes (v : V) (a : JointDraw ζ) (i j : Hesse) (ne : i ≠ j) :
    IsUnit ((jointPt ζ v a j).1 - (jointPt ζ v a i).1) := (a v).property.2.2 _ _ ne

variable [∀ v, Fintype (R v)]

set_option exponentiation.threshold 2048 in
theorem draw_small {S : Type*} [CommRing S] [Fintype S]
    (rate : nonunitRate S ≤ 1/2^816) : 2^16 * nonunitRate S ≤ 1 := by
  exact (mul_le_mul_of_nonneg_left rate (by norm_num : (0:ℝ) ≤ 2^16)).trans (by norm_num)

theorem joint_nonempty (hz : ∀ v, (ζ v)^2 + ζ v + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816) : Nonempty (JointDraw ζ) :=
  ⟨fun v => Classical.choice (draw_nonempty (hz v) (draw_small (hr v)))⟩

variable [Fintype V] [DecidableEq V]

theorem jointDrawLaw (hz : ∀ v, (ζ v)^2 + ζ v + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816) (v : V) :
    DrawLaw (jointPt ζ v) := by
  have nb (u : V) := draw_nonempty (hz u) (draw_small (hr u))
  have unif := expect_coordinate (fun u => DrawMatrices (ζ u)) nb v
  have D := drawLaw (hz v) (draw_small (hr v))
  constructor
  · intro i j k g f nn
    let F (M : DrawMatrices (ζ v)) :=
      f (drawPt (ζ v) M.val i) (drawPt (ζ v) M.val j) (drawPt (ζ v) M.val k)
    exact (unif F).trans_le (D.triple i j k g f nn)
  · intro i j k m g im jm bad f nn
    let F (M : DrawMatrices (ζ v)) :=
      f (drawPt (ζ v) M.val i) (drawPt (ζ v) M.val j)
        (drawPt (ζ v) M.val k) (drawPt (ζ v) M.val m)
    exact (unif F).trans_le (D.partner i j k m g im jm bad f nn)

theorem joint_pole_rate [∀ v, Nontrivial (Z v)]
    (hz : ∀ v, (ζ v)^2 + ζ v + 1 = 0) (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (π : ∀ v, R v →+* Z v) (v : V) (t : TripleIndex) (b : Z v) :
    prob (fun a => poleTest ζ π v t a b) ≤ 2/(2^816:ℝ) := by
  apply ((jointDrawLaw hz hr v).pole_residue (joint_slopes v) t.property (π v) b).trans
  rw [← mul_one_div (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hr v) (by norm_num)

#print axioms joint_nonempty
#print axioms jointDrawLaw
#print axioms joint_pole_rate
end ConcreteF.Final

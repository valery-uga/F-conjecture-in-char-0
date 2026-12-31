import ObserveExperiment

/-! The degree-two moment equations for three distinct parameters.
A zero quadratic direction also handles the degree-one charts. -/
open scoped Classical
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
variable {k : Type*} [Field k] {a b c : k}

def coeff (x y z a b c : k) := (z - (b+c)*y + b*c*x)/((a-b)*(a-c))

theorem moments (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x y z : k) :
    let u := coeff x y z a b c
    let v := coeff x y z b a c
    let w := coeff x y z c a b
    u+v+w = x ∧ a*u+b*v+c*w = y ∧ a^2*u+b^2*v+c^2*w = z := by
  have h₁ := sub_ne_zero.mpr ab
  have h₂ := sub_ne_zero.mpr ac
  have h₃ := sub_ne_zero.mpr bc
  simp only [coeff,show b-a = -(a-b) by ring,show c-a = -(a-c) by ring,
    show c-b = -(b-c) by ring]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

def orbit (U V W : RatFunc k) (a : k) := U + C a*V + C a^2*W

theorem interpolate (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x y z : k) (U V W : RatFunc k) :
    C (coeff x y z a b c) * orbit U V W a +
    C (coeff x y z b a c) * orbit U V W b +
    C (coeff x y z c a b) * orbit U V W c =
      C x*U + C y*V + C z*W := by
  obtain ⟨l,m,r⟩ := moments ab ac bc x y z
  have h := congrArg (C : k → RatFunc k) l
  have i := congrArg (C : k → RatFunc k) m
  have j := congrArg (C : k → RatFunc k) r
  simp only [map_add,map_mul,map_pow] at h i j
  unfold orbit
  linear_combination U*h + V*i + W*j

#print axioms interpolate
end ConcreteF.Windows.Observe

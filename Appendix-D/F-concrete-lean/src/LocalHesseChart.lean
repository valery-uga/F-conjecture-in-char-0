import LocalHesse

/-!
# Nine explicit sections, equation (3.3)

Store each coefficient as a pair of integers a,b for a+bζ. In the order
of the Hesse columns used by FullProof.lean the groups are cyclically
permuted: its group 0 is the middle formula, group 1 the last formula,
group 2 the first formula. The exponent of ζ is unchanged.
-/
open scoped Classical Polynomial
open RationalSections.Rooted RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.Nine

def slopePair (i : Hesse) : ℤ × ℤ :=
  ![![(4,0), (-4,8), (-12,-8)],
    ![(-6,0), (10,8), (2,-8)],
    ![(-1,0), (-4,-6), (2,6)]] i.1 i.2

def interceptPair (i : Hesse) : ℤ × ℤ :=
  ![![(2,0), (0,2), (-2,-2)],
    ![(-2,0), (2,2), (0,-2)],
    ![(0,0), (0,0), (0,0)]] i.1 i.2

theorem coefficient_bound : ∀ i : Hesse,
    (slopePair i).1.natAbs ≤ 12 ∧ (slopePair i).2.natAbs ≤ 12 ∧
    (interceptPair i).1.natAbs ≤ 12 ∧ (interceptPair i).2.natAbs ≤ 12 := by
  decide +kernel

theorem slopePair_inj : Function.Injective slopePair := by
  have all : ∀ i j, slopePair i = slopePair j → i = j := by decide +kernel
  exact fun _ _ => all _ _

variable {K : Type*} [Field K]

def atRoot (z : K) (a : ℤ × ℤ) := (a.1 : K) + (a.2 : K) * z

def slope (z : K) (i : Hesse) := atRoot z (slopePair i)
def intercept (z : K) (i : Hesse) := atRoot z (interceptPair i)
def labels (z : K) : Hesse → RatFunc K :=
  polynomials (affine (slope z) (intercept z))

variable {z : K}

theorem quadratic (hz : z^3 = 1) (hne : z ≠ 1) : z^2 + z + 1 = 0 := by
  apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by linear_combination hz)).resolve_left
  exact sub_ne_zero.mpr hne

theorem slope_inj [CharZero K] (hz : z^3 = 1) (hne : z ≠ 1) :
    Function.Injective (slope z) := by
  intro i j e
  let a := (slopePair i).1 - (slopePair j).1
  let b := (slopePair i).2 - (slopePair j).2
  have eq : (a:K) + (b:K) * z = 0 := by
    unfold a b
    push_cast
    unfold slope atRoot at e
    linear_combination e
  have h : (a:K)^2 - (a:K)*(b:K) + (b:K)^2 = 0 := by
    linear_combination ((a:K) - (b:K) - b*z) * eq + (b:K)^2 * quadratic hz hne
  have he : a^2 - a*b + b^2 = 0 := by exact_mod_cast h
  have hb : b = 0 := by nlinarith [sq_nonneg (2*a-b)]
  have ha : a = 0 := by rw [hb] at he; nlinarith
  exact slopePair_inj (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))

/-- The normalized inverse to the three rows used in Section 3. -/
private def invChart (a b : K) : Col K :=
  a • (1,1,0) + b • (-4,-4,3) + (4,-2,0)

private lemma invChart_eq [CharZero K] (P : Col K) (a b : K)
    (e : a * (P.1-P.2.1) = 2*(P.1 + 2*P.2.1 + 4*P.2.2))
    (f : b * (P.1-P.2.1) = 2*P.2.2) :
    P = ((P.1-P.2.1)/6) • invChart a b := by
  ext <;> simp only [invChart,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  · linear_combination -e/6 + 2*f/3
  · linear_combination -e/6 + 2*f/3
  · linear_combination -f/2

set_option maxHeartbeats 1000000 in
theorem chart_eq [CharZero K] (hz : z^3 = 1) (hne : z ≠ 1) :
    chart (column z) (slope z) (intercept z) := by
  have q := quadratic hz hne
  have h0 : z ≠ 0 := by intro e; simp [e] at hz
  have h1 : 1+z ≠ 0 := by
    intro e
    have h' : z^2 = 0 := by linear_combination q - e
    exact pow_ne_zero 2 h0 h'
  have h2 : 1+z^2 ≠ 0 := by
    intro e
    apply h0
    linear_combination q - e
  refine ⟨(1,1,0),(-4,-4,3),(4,-2,0), ?_⟩
  rintro ⟨i,j⟩
  let v := column z (i,j)
  refine ⟨(v.1-v.2.1)/6, div_ne_zero ?_ (by norm_num), invChart_eq _ _ _ ?_ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [v,column,cubics,h0,h1,h2,sub_neg_eq_add]
  · fin_cases i <;> fin_cases j <;>
      norm_num [slope,atRoot,slopePair,column,cubics] <;>
      first | ring1 | linear_combination 8*q | linear_combination -8*q |
        linear_combination -6*q | linear_combination 6*z*q | linear_combination 8*hz
  · fin_cases i <;> fin_cases j <;>
      norm_num [intercept,atRoot,interceptPair,column,cubics] <;>
      first | ring1 | linear_combination 2*q | linear_combination -2*q |
        linear_combination 2*hz

#print axioms slope_inj
#print axioms chart_eq
end ConcreteF.Nine

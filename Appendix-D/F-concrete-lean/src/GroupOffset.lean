import GroupNormal

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}
open ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open Regular (parentRow)
open RationalSections.LabelHeight (sub_comp)
variable {y z : Pt Ground} {v : AllPlaces Ground} {ρ : ℝ} {g : Posn Ground}
open RationalSections.LabelHeight (sub_var lin)
variable {p q r b : Ground} {s a : Groundˣ} {ε M : ℝ}

def adjustment (y : Pt Ground) (a s : Groundˣ) (b : Ground) (h : RatFunc Ground) :=
  h - sec y + C s.val * sub a b (sec y)

theorem adjust_formula (y : Pt Ground) (a s : Groundˣ) (b p q r : Ground) :
    adjustment y a s b (poly p q r) =
      poly p (q+(s.val*a.val-1)*y.1) (r+s.val*b*y.1+(s.val-1)*y.2) := by
  simp only [adjustment,poly,sec,lin,map_add,map_mul,map_sub,map_one,sub_const,sub_var]
  ring

theorem adjust_size (lo : ε ≤ 1)
    (hs : placeNorm v (s.val-1) ≤ ε) (ha : placeNorm v (a.val-1) ≤ ε)
    (hb : placeNorm v b ≤ ε) (hy : placeNorm v y.1 ≤ M) (hz : placeNorm v y.2 ≤ M)
    (hq : placeNorm v q ≤ ε) (hr : placeNorm v r ≤ ε) :
    placeNorm v (q+(s.val*a.val-1)*y.1) ≤ ε*(1+3*M) ∧
    placeNorm v (r+s.val*b*y.1+(s.val-1)*y.2) ≤ ε*(1+3*M) := by
  have ne := ((placeNorm v).nonneg _).trans hb
  have left := (placeNorm v).add_le q ((s.val*a.val-1)*y.1)
  have a1 : placeNorm v ((s.val*a.val-1)*y.1) ≤ 3*ε*M := by
    rw [map_mul]
    exact mul_le_mul (near_times _ hs ha lo) hy ((placeNorm v).nonneg _) (by positivity)
  have b1 : placeNorm v (s.val*b*y.1) ≤ 2*ε*M := by
    rw [map_mul,map_mul]
    exact mul_le_mul (mul_le_mul (near_two _ hs lo) hb ((placeNorm v).nonneg _) (by norm_num))
      hy ((placeNorm v).nonneg _) (by positivity)
  have b2 : placeNorm v ((s.val-1)*y.2) ≤ ε*M := by
    rw [map_mul]
    exact mul_le_mul hs hz ((placeNorm v).nonneg _) ne
  exact ⟨left.trans ((add_le_add hq a1).trans_eq (by ring)),
    ((placeNorm v).add_le _ _).trans ((add_le_add
      (((placeNorm v).add_le _ _).trans (add_le_add hr b1)) b2).trans_eq (by ring))⟩

theorem adjust_depth {h : RatFunc Ground} (ha : C a.val ∈ opSet omegaK d)
    (hs : C s.val ∈ opSet omegaK d) (hb : C b ∈ opSet omegaK d)
    (hy : Bdd omegaK d y) (hh : h ∈ opSet omegaK d) :
    adjustment y a s b h ∈ opSet omegaK (d+d+6) := by
  have base := sub_mem ha hb hy.sec_mem
  have left := opSet_sub (opSet_mono _ (Nat.le_add_right _ 2) hh) hy.sec_mem
  exact opSet_add (opSet_mono _ (by omega) left)
    (opSet_mul (opSet_mono _ (by omega) hs) base)

#print axioms adjust_size
end ConcreteF.Windows.Observe

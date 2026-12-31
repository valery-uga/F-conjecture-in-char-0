import ObserveStar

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
variable {h : RatFunc Ground} {w : A → RatFunc Ground} {n : ℕ}
    {T : Table Ground} {f Y : T.Point → ℝ} {e δ ε M : ℝ} {g : Posn Ground}

namespace Prepared
variable (p : Prepared starred v m x d h w)

def wordCost (d m n : ℕ) := d+13+m*(m*n)+2

theorem delta_small (p : Prepared starred v m x d h w) (hd : E x ≤ d)
    (i : Fin m) (u z : Draw A (Fin m) n) :
    C (p.b.delta i u z) ∈ opSet omegaK (wordCost d m n) := by
  have par (j) := opSet_mono _ (hd.trans (Nat.le_add_right _ 8)) (p.params j)
  rw [BasisData.delta,map_sub]
  exact opSet_mono _ (Nat.le_succ _) (opSet_sub (word_depth p.b par p.depth i z)
    (word_depth p.b par p.depth i u))

theorem scalar_small (p : Prepared starred v m x d h w) (hd : E x ≤ d)
    (i : Fin m) (u z : Draw A (Fin m) n) :
    C (1+p.b.delta i u z) ∈ opSet omegaK (wordCost d m n+1) := by
  rw [map_add,map_one]
  exact opSet_add (opSet_one _ _) (p.delta_small hd i u z)

theorem test (p : Prepared starred v m x d h w) (big : primeP ≤ x)
    (hm : m ≤ x) (hn : n ≤ x) (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    (ha : placeNorm v a ≤ M) (hb : placeNorm v b ≤ M) (hc : placeNorm v c ≤ M)
    (lin : linear = true → a = 0) (le : (x:ℝ)⁻¹ ≤ ε) (price : 11*(x:ℝ)⁻¹*M ≤ ε)
    (diff : ∀ i (u z : Draw A (Fin m) n), placeNorm v (p.b.delta i u z) ≤ (x:ℝ)⁻¹ →
      rootNorm T (shift T (translateAt g (C (p.b.delta i u z)*p.b.line i)) Y - Y) ≤ 2*δ)
    (move : ∀ i (u z : Draw A (Fin m) n) (s : Groundˣ), s.val = 1 + p.b.delta i u z →
      let y := fixAt (poly a b c) (p.b.s i) (p.b.t i) s
      ChartMotion (placeNorm v) ε linear starred y → rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ) :
    Nonempty (Test T f Y g (poly a b c) h w e δ m n) := by
  have xx := E.grows x
  have up := big.trans xx
  have cap := scale_price up (hm.trans xx) (hn.trans xx) xx (primeP_prime.pos.trans_le big)
  have lt : (x:ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast primeP_prime.one_lt.trans_le big)
  exact window_test (placeNorm v) p.b samples powers (Nat.cast_nonneg _)
    (by unfold third second; positivity)
    (fun i j l => bound_cost up v (p.params i) (p.params j) (p.params l))
    p.small cap lt ha hb hc lin p.fixed le price p.close diff move

#print axioms test
end Prepared
end ConcreteF.Windows.Observe

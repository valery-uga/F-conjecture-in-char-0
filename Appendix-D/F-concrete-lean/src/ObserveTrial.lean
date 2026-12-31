import ObserveAllowed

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
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {i n : ℕ} {s : Schedule N} {p q r : Ground} {e : ℝ} {Y : T.Point → ℝ}

def Anchor (linear : Bool) (B : ℕ) (x : RatFunc Ground) :=
  ∃ a b c, x = poly a b c ∧ (linear = true → a = 0) ∧
    C a ∈ opSet omegaK B ∧ C b ∈ opSet omegaK B ∧ C c ∈ opSet omegaK B

def General (linear starred : Bool) (B : ℕ) (x : RatFunc Ground) :=
  ∃ a b c, x = poly a b c ∧ Direction linear starred B a b c

theorem weaken {t u : ℝ} {y : Posn Ground} (le : t ≤ u)
    (h : ChartMotion (placeNorm v) t linear starred y) : ChartMotion (placeNorm v) u linear starred y := by
  obtain ⟨a,b,c,d,j,l,eq,lin,st,h1,h2,h3,h4,h5,h6⟩ := h.data
  exact ⟨a,b,c,d,j,l,eq,lin,st,h1.trans le,h2.trans le,h3.trans le,h4.trans le,h5.trans le,h6.trans le⟩

namespace Schedule
theorem moves.trial (mv : s.moves T g linear starred v f δ) (hi : i < N)
    (hg : small omegaK (s.D i) g) (hv : v ∈ sites (s.B (i+1)))
    (hm : m ≤ s.B (i+1)) (hn : n ≤ s.B (i+1))
    (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    {anchor direction : RatFunc Ground} (point : Anchor linear (s.B (i+1)) anchor)
    (gen : General linear starred (s.request i) direction)
    (diff : ∀ y ∈ s.ladder.tests i linear v, rootNorm T (shift T (translateAt g y) Y - Y) ≤ 2*δ) :
    Nonempty (Test T f Y g anchor direction
      (fun j : ↥(s.ladder.inner i linear v) => j.val) e δ m n) := by
  obtain ⟨p,q,r,rfl,lin,hp,hq,hr⟩ := point
  obtain ⟨a,b,c,rfl,d⟩ := gen
  have wide := s.room i hi
  have high := (s.big (i+1)).trans wide
  have reduce := WordEst.inv_mono (Regular.p100 (s.big (i+1))) wide
  have bd := (s.narrow i hi).trans (s.base i)
  exact stage (w:=fun j : ↥(s.ladder.inner i linear v) => j.val) high bd (hm.trans wide) (hn.trans wide) samples powers (Residual.FixedField.sites_mono wide hv) d
    (fun j => s.narrow_list hi j.property) (opSet_mono _ wide hp) (opSet_mono _ wide hq) (opSet_mono _ wide hr) lin hg
    (fun y hy => diff y (s.later_list hi (box_mono le_rfl (div_le_div_of_nonneg_right reduce (by norm_num)) hy)))
    (fun y hy hs => mv i hi y (weaken reduce hy) (hs.mono ((s.later i hi).trans (by omega))))

#print axioms moves.trial
end Schedule
end ConcreteF.Windows.Observe

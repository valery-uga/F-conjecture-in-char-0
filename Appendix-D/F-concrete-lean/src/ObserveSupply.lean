import ObserveReserve

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts
variable {T : Table Ground} {t x b j : ℕ} {g : Posn Ground} {v : AllPlaces Ground}
    {star linear : Bool} {f : T.Point → ℝ} {δ : ℝ}

structure Supply (T : Table Ground) (x j : ℕ) (g : Posn Ground) (star : Bool)
    (v : AllPlaces Ground) (f : T.Point → ℝ) (δ : ℝ) : Prop where
  finite : FiniteVec T f
  pos : 0 ≤ f
  drift : ∀ y, ChartMotion (placeNorm v) (x:ℝ)⁻¹ false star y →
    small omegaK (cutoffDepth (jump j x)) (g*y*g⁻¹) →
    rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ

theorem anchor_up {u : RatFunc Ground} (h : Anchor linear b u) (le : b ≤ x) :
    Anchor linear x u := by
  obtain ⟨a,b,c,eq,z,ha,hb,hc⟩ := h
  exact ⟨a,b,c,eq,z,opSet_mono _ le ha,opSet_mono _ le hb,opSet_mono _ le hc⟩

theorem quadratic {ε : ℝ} {y : Posn Ground} (h : ChartMotion (placeNorm v) ε linear star y) :
    ChartMotion (placeNorm v) ε false star y := by
  obtain ⟨a,b,c,d,i,j,eq,_,h⟩ := h.data
  exact ⟨a,b,c,d,i,j,eq,by simp,h⟩

def clipped (T : Table Ground) (t x j : ℕ) (f : T.Point → ℝ) :=
  trim T (cutoffDepth (jump j x)) (duration t) f

def chart (t : ℕ) (h : Supply T x j g star v f δ) (linear : Bool) (u : Fin 3 → RatFunc Ground) :
    Chart T := ⟨linear,star,v,g,u,clipped T t x j f,trim_finite h.finite⟩

def schedule (j : ℕ) (big : primeP ≤ t) (le : E t ≤ x) :=
  plan j (big.trans ((E.grows _).trans le)) ((paid big).2.2.2.2.2.trans le)

theorem Supply.allowed (h : Supply T x j g star v f δ) (big : primeP ≤ t) (le : E t ≤ x)
    (hg : small omegaK x g) (hv : v ∈ sites x)
    {u : Fin 3 → RatFunc Ground} (hu : ∀ j, Anchor linear x (u j)) :
    (chart t h linear u).allowed (schedule j big le)
      (δ + error t/100 * rootNorm T f) := by
  have high := big.trans ((E.grows _).trans le)
  constructor
  · intro i hi y hy sm
    have up := base_low x (steps t) (i+1)
    have width := WordEst.inv_mono (Regular.p100 high) up
    have dep := sm.mono (front_cap (high.trans ((jump j).grows x)) (hi.trans_le ((paid big).2.2.2.2.2.trans (le.trans ((jump j).grows x)))))
    have z := h.drift y (weaken width (quadratic hy)) dep
    exact (trim_drift (K:=duration t) dep h.finite).trans (add_le_add z
      (le_of_eq (by rw [rate_cut])))
  intro i _
  have a := base_low x (steps t) (i+1)
  exact ⟨hg.mono (((jump j).grows x).trans (((jump 21).grows _).trans (front_high (jump j x) i))),sites_mono a hv,
    fun j => anchor_up (hu j) a⟩

#print axioms Supply.allowed
end ConcreteF.Windows.Observe

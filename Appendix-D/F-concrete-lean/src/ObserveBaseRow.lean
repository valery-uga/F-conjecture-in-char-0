import ObserveMatrixRows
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
variable {B : ℕ} {h l : RatFunc Ground}

def rowPrice (B : ℕ) : ℝ := 2*scalarBound B + 1

theorem basic_diff (big : primeP ≤ B) (hx : Anchor linear B h) (hy : Anchor linear B l) :
    h-l ∈ box linear v (lineDepth B) (rowPrice B) := by
  obtain ⟨a,b,c,rfl,p,ha,hb,hc⟩ := hx
  obtain ⟨x,y,z,rfl,q,hx,hy,hz⟩ := hy
  have up : B+1 ≤ lineDepth B := Nat.add_le_add ((E.grows _).trans (E.grows _)) (by decide)
  have step (s t : Ground) (hs : C s ∈ opSet omegaK B) (ht : C t ∈ opSet omegaK B) :
      C (s-t) ∈ opSet omegaK (lineDepth B) ∧ placeNorm v (s-t) ≤ rowPrice B := by
    rw [map_sub C]
    refine ⟨opSet_mono _ up (opSet_sub hs ht), (map_sub_le_add _ _ _).trans ?_⟩
    exact (add_le_add (ground_at big hs v) (ground_at big ht v)).trans
      (by unfold rowPrice; linarith only)
  refine mem_box.mpr ⟨a-x,b-y,c-z,?_,fun e => by rw [p e,q e,sub_self],
    (step _ _ ha hx).1,(step _ _ hb hy).1,(step _ _ hc hz).1,
    (step _ _ ha hx).2,(step _ _ hb hy).2,(step _ _ hc hz).2⟩
  simp only [poly,map_sub]
  ring

theorem ratio_depths {r : Ground} (hr : C r ∈ opSet omegaK d) :
    C (alpha r) ∈ opSet omegaK (d+3) ∧ C (beta r) ∈ opSet omegaK (d+3) ∧
    C (gamma r) ∈ opSet omegaK (d+5) := by
  have two : C (2:Ground) ∈ opSet omegaK (d+1) := by
    rw [←one_add_one_eq_two,map_add,map_one]
    exact opSet_add (opSet_one _ _) (opSet_one _ _)
  have a : C (alpha r) ∈ opSet omegaK (d+3) := by
    rw [alpha,map_sub,map_mul,pow_two,map_mul]
    exact opSet_sub (opSet_mono _ (Nat.le_succ _) two) (opSet_mul two (opSet_mul hr hr))
  have b : C (beta r) ∈ opSet omegaK (d+3) := by
    rw [beta,map_sub,map_div₀,map_one]
    exact opSet_mono _ (Nat.le_succ _) (opSet_sub (opSet_one _ _) (opSet_div (opSet_one _ _) hr))
  refine ⟨a,b,?_⟩
  rw [gamma,map_add,map_add,map_sub C r,map_one]
  exact opSet_add (opSet_add a b) (opSet_mono _ (by omega) (opSet_sub hr (opSet_one _ _)))

#print axioms ratio_depths
end ConcreteF.Windows.Observe

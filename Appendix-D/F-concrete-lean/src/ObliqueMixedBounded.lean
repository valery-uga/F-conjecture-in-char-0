import ObliqueMixedCost

/-! # A bounded mixed two-center witness on the child base -/
open scoped Classical
open ExplicitCurve (E)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_nonempty)
open ConcreteF.Motions ConcreteF.JointWindow ConcreteF.Windows
noncomputable section
namespace ConcreteF.ObliqueMixed
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {x y : ℕ} {β τ η v : ℝ} {c : Ground} {m : Posn Ground}
    {T : Table Ground} {f g b : T.Point → ℝ} {S : Places}

theorem Strong.covered_at {U : Ground → Posn Ground} {D' : Groundˣ → Posn Ground}
    {d : ℕ} (h : Strong T U D' S v β τ η d f g b) (big : primeP ≤ x)
    (hp : Valid β τ η) (bp : (x:ℝ)⁻¹ ≤ β) (tp : (x:ℝ)⁻¹ ≤ τ) :
    mass T.wt (fun i => τ ≤ atCore T f i ∧ τ ≤ atCore T g i ∧
      atCore T b i < (E x:ℝ)⁻¹) < β := by
  refine (mass_mono T.wt_nn ?_).trans_lt h.covered
  rintro i ⟨p,q,r⟩
  exact ⟨p,q,r.trans_le (level_paid big hp bp tp)⟩

theorem bounded_wide (big : primeP ≤ x) (early : E x ≤ y) (hp : Valid β τ η)
    (bp : (x:ℝ)⁻¹ ≤ β) (tp : (x:ℝ)⁻¹ ≤ τ) (ep : (x:ℝ)⁻¹ ≤ η)
    (hc : c ≠ 0) (mc : RatFunc.C c ∈ opSet omegaK y)
    (hf : UnitVector T f) (hg : UnitVector T g) (sub : S ⊆ sites y) (width : (y:ℝ)⁻¹ ≤ v)
    (df : Near T f (fun r => m * Child.base c r * m⁻¹) S v (Windows.jump 12 y) (E x:ℝ)⁻¹)
    (dg : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (Windows.jump 12 y) →
      rootNorm T (shift T (m * Child.base 0 r * m⁻¹) g-g) ≤ (E x:ℝ)⁻¹) :
    ∃ b : T.Point → ℝ, Strong T (fun s => m * baseShift (c*s) * m⁻¹)
        (fun r => m * Child.base 0 r * m⁻¹) (sites y) (y:ℝ)⁻¹ β τ η (testDepth y) f g b ∧
      ∀ (e : Ground) (r : Groundˣ), RatFunc.C e ∈ opSet omegaK y →
        RatFunc.C r.val ∈ opSet omegaK y → window (sites y) 2 r.val →
        rootNorm T (shift T (m * Child.base e r * m⁻¹) b-b) ≤ 4*η := by
  have high := big.trans ((E.grows _).trans early)
  have lo := primeP_prime.pos.trans_le high
  have live : (sites y).Nonempty := Finset.nonempty_coe_sort.mp (sites_nonempty y)
  obtain ⟨acc,len⟩ := rates big hp bp tp ep
  have cost := budget_paid high (len.trans early)
  obtain ⟨b,h,all⟩ := combine_base hc hp live (inv_pos.mpr (Nat.cast_pos.mpr lo))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr lo)) hf hg
    (df.weaken sub width cost acc) (fun r mr => (dg r (opSet_mono _ cost mr)).trans acc)
  refine ⟨b,h,?_⟩
  intro e r me mr wr
  obtain ⟨z,mz,wz,hit⟩ := contracting high (len.trans early) (displacement high mc me mr)
  have dep : y ≤ testDepth y :=
    (E.grows _).trans ((E.grows _).trans ((E.grows _).trans (Nat.le_succ _)))
  exact all e r z (opSet_mono _ dep mr) wr mz wz hit

theorem bounded (big : primeP ≤ x) (early : E x ≤ y) (hp : Valid β τ η)
    (bp : (x:ℝ)⁻¹ ≤ β) (tp : (x:ℝ)⁻¹ ≤ τ) (ep : (x:ℝ)⁻¹ ≤ η)
    (hc : c ≠ 0) (mc : RatFunc.C c ∈ opSet omegaK y)
    (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Near T f (fun r => m * Child.base c r * m⁻¹) (sites y) (y:ℝ)⁻¹
      (Windows.jump 12 y) (E x:ℝ)⁻¹)
    (dg : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (Windows.jump 12 y) →
      rootNorm T (shift T (m * Child.base 0 r * m⁻¹) g-g) ≤ (E x:ℝ)⁻¹) :
    ∃ b : T.Point → ℝ, Strong T (fun s => m * baseShift (c*s) * m⁻¹)
        (fun r => m * Child.base 0 r * m⁻¹) (sites y) (y:ℝ)⁻¹ β τ η (testDepth y) f g b ∧
      ∀ (e : Ground) (r : Groundˣ), RatFunc.C e ∈ opSet omegaK y →
        RatFunc.C r.val ∈ opSet omegaK y → window (sites y) 1 r.val →
        rootNorm T (shift T (m * Child.base e r * m⁻¹) b-b) ≤ 4*η := by
  obtain ⟨b,h,all⟩ := bounded_wide big early hp bp tp ep hc mc hf hg
    (Finset.Subset.refl _) le_rfl df dg
  exact ⟨b,h,fun e r me mr wr => all e r me mr (fun a ha => (wr a ha).trans one_le_two)⟩

#print axioms Strong.covered_at
#print axioms bounded_wide
#print axioms bounded
end ConcreteF.ObliqueMixed

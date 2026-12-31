import ColorInput

/-! The only remaining analytic inputs here concern movement of colors
and the exclusion of complex places on the horizontal event. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1300000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x}

theorem middle_exists (env : Envelope T) (motion : ColorEstimates T) (a : First T x)
    (hy : Inner a.clock y) : Nonempty (Mid a y) := by
  have big := a.enough.trans hy.early
  have room := (jump_order (by decide : 93000+1200 ≤ 300000) y).trans (inner_action a hy)
  obtain ⟨t⟩ := Regular.tags 93000 env big room
  obtain ⟨v⟩ := motion.anchor (t.colorInput big room a.injective)
    90000 80000 (by decide) (by decide)
  exact ⟨⟨t,v.atTime,v.low,v.high,v.d,v.bound,v.move⟩⟩

theorem finishing_exists (env : Envelope T) (motion : ColorEstimates T) (m : Mid a y)
    (hy : Inner a.clock y) : Nonempty (Finishing m) := by
  have big := (m.big hy).trans ((jump 6).grows m.atTime)
  have room := m.next_cost.trans (inner_action a hy)
  obtain ⟨t⟩ := Regular.tags 76000 env big room
  obtain ⟨v⟩ := motion.ball (t.colorInput big room a.injective)
    75000 20000 (by decide) (by decide)
  exact ⟨⟨t,v.atTime,v.low,v.high,v.d,v.bound,v.error,v.sum,v.move⟩⟩

theorem initial_exists (motion : ColorEstimates T) (o : Initial.Offer T x)
    (hx : Outer x) (live : Initial.Live o) : Nonempty (Initial.EarlyMovement o) := by
  obtain ⟨v⟩ := motion.ball (Initial.colorInput o hx live) 500000 400000 (by decide) (by decide)
  exact ⟨⟨v.atTime,v.low,v.high,v.d,fun i => ⟨(v.bound i).1.ne'⟩,
    fun i => (v.bound i).2.trans (first_ge _),v.error,v.sum.trans
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^30) (pow_le_pow_right₀ (by norm_num) (by decide : 30 ≤ 900))),v.move⟩⟩

def ComplexEstimate (T : Table Ground) := ∀ (x : ℕ), Outer x → ∀ o : Initial.Offer T x,
  Initial.Live o → Initial.ComplexOnly o

theorem from_colors (env : Envelope T) (motion : ColorEstimates T) (arch : ComplexEstimate T) :
    Localized T := by
  intro x hx
  obtain ⟨o,large,same⟩ := Initial.long_offer env.charts.core hx
  have live : Initial.Live o := ⟨large,same⟩
  have ex := arch x hx o live
  obtain ⟨mv⟩ := initial_exists motion o hx live
  let a := Initial.firstAt o env.charts.core hx ex mv
  refine ⟨a,?_⟩
  intro y hy
  obtain ⟨m⟩ := middle_exists env motion a hy
  obtain ⟨z⟩ := finishing_exists env motion m hy
  exact ⟨z.toSecond hy,Initial.tests _ live (Initial.ready_both z env hy)⟩

theorem positive_of_colors
    (motion : ∀ T : Table Ground, Envelope T → ColorEstimates T)
    (arch : ∀ T : Table Ground, Envelope T → ComplexEstimate T) :
    checkProposed = true :=
  positive_of_envelope fun T env => from_colors env (motion T env) (arch T env)

#print axioms positive_of_colors
end ConcreteF.Windows

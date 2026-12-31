import RegularRates

/-!
# Regular horizontal localization at the explicit hierarchy levels

The starting integer b can accommodate any requested accuracy with
reciprocal at most b. For an arbitrary continuation K the result is
available at H₆(K)(E(frameSize(E b))). In particular, for continuation
Hⱼ[id] all prices fit H_{j+8}[id](b).
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.CRT ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u b x t d : ℕ} {α η : ℝ}

def drift (t : ℕ) := ((t:ℝ)^51)⁻¹
def overhead (b : ℕ) := E (frameSize (E b))
def mark (b : ℕ) := (E b:ℝ)⁻¹

theorem drift_rate (big : primeP ≤ t) : Rate t 1 (drift t) := by
  have lo := p100 big
  have h := (Within.start (by omega : 2 ≤ t) (le_refl t)).pow
    (Within.start (by omega) (show 51 ≤ t by omega))
  unfold drift; rw [← Nat.cast_pow]
  exact Rate.of_inv h (by positivity)

theorem drift_le (big : primeP ≤ t) : drift t ≤ 1 := by
  have p : (1:ℝ) ≤ t := by exact_mod_cast primeP_prime.pos.trans_le big
  exact inv_le_one_of_one_le₀ (one_le_pow₀ p)

theorem drift_small (big : primeP ≤ x) (loss : (x:ℝ)⁻¹ ≤ α) (sη : (x:ℝ)⁻¹ ≤ η) :
    drift (frameSize x) ≤ 2*Signed.workError (x:ℝ)⁻¹ α (starRate x) η := by
  have high := million (frame_big big)
  have r := reciprocal_frame big
  have h : drift (frameSize x) ≤ Signed.workError (x:ℝ)⁻¹ α (starRate x) η :=
    Signed.tolerance_lower high r (r.trans loss) (star_precision big) (r.trans sη)
  exact h.trans (by linarith only [h,(drift_rate (frame_big big)).pos])

theorem base_rate (high : primeP ≤ b) (la : (b:ℝ)⁻¹ ≤ α) :
    mark b ≤ (α^3/2^16)/4 := by
  have l := huge high
  have q := (Rate.small high la).pow (by omega : 3 ≤ b)
  have f := q.by_num (n:=2^16) (2^16) (by norm_num) (by decide) (by omega)
  have g := f.by_num (n:=4) 4 (by norm_num) (by decide) (by omega)
  exact g.lower (by omega)

theorem ready (big : primeP ≤ u) (le : u ≤ b)
    (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (b:ℝ)⁻¹ ≤ η) :
    Ready u (E b) (overhead b) α (mark b) η (drift (frameSize (E b))) := by
  have high := big.trans le
  have x := high.trans (E.grows _)
  have y := frame_big x
  have v := WordEst.inv_mono (p100 high) (E.grows _)
  have r := v.trans la
  have q := v.trans he
  have up := (SecondChart.plus_nine (p100 high)).trans (Budget.ground_le_E _)
  refine ⟨x,(show u+2 ≤ b+9 by omega).trans up,(frame_le _).trans (E.grows _),
    r,ha,le_rfl,base_rate high la,threshold_rate big le la ha,q,
    drift_small x r q,?_⟩
  exact full_payment big (le.trans ((E.grows _).trans (frame_le _)))
    ((reciprocal_frame x).trans r) ha (drift_rate y) (drift_le y)

theorem actual (K : Size) (core : Core T) (big : primeP ≤ u) (le : u ≤ b)
    (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (b:ℝ)⁻¹ ≤ η)
    (room : H 6 K (overhead b) ≤ actionDepth) :
    Nonempty (Offer T K u (H 6 K (overhead b)) α (mark b) η) :=
  introduce (ready big le la ha he) core K room

theorem price (high : primeP ≤ b) : overhead b ≤ jump 5 b := by
  have m : E b ≤ jump 0 b := E_le_jump 0 _
  have e : starInput (E b) ≤ jump 1 b := (star_paid (high.trans (E.grows _))).trans
    (Price.budget m)
  exact Price.budget (Price.budget (Price.budget (Price.budget e)))

theorem later (l b : ℕ) : H 6 (jump l) b ≤ jump (l+7) b := by
  rw [jump_eq, jump_eq]
  let G := H (l+6)
  have q : H 6 (H l ExplicitCurve.identity) ≤ G (H l ExplicitCurve.identity) :=
    levels_mono (Nat.le_add_left _ _) _
  have p := G.mono (levels_mono (Nat.le_add_right l 6) ExplicitCurve.identity)
  exact (q b).trans ((p b).trans (repeat_level G (srefl ExplicitCurve.identity)
    (two_le_count b) b))

theorem below (high : primeP ≤ b) (j : ℕ) :
    H 6 (jump j) (overhead b) ≤ jump (j+8) b :=
  (later j _).trans (((jump _).mono (price high)).trans
    (jump_comp (Nat.lt_succ_self _) (by omega)))

def Offer.raise {K : Size} {τ : ℝ} (v : Offer T K u d α τ η) {d' : ℕ}
    (le : d ≤ d') : Offer T K u d' α τ η where
  s := v.s
  big := v.big
  old := v.old
  w := v.w
  earlier := v.earlier
  cost i := (v.cost i).trans le
  y := v.y
  family := v.family
  value := v.value
  cover := v.cover

theorem at_level (j : ℕ) (core : Core T) (big : primeP ≤ u) (le : u ≤ b)
    (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (b:ℝ)⁻¹ ≤ η)
    (room : jump (j+8) b ≤ actionDepth) :
    Nonempty (Offer T (jump j) u (jump (j+8) b) α (mark b) η) := by
  have h := below (big.trans le) j
  obtain ⟨o⟩ := actual (jump j) core big le la ha he (h.trans room)
  exact ⟨o.raise h⟩

#print axioms actual
#print axioms below
#print axioms at_level
end ConcreteF.Windows.Regular

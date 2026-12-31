import RegularOrder
import SupportedOnly

/-!
# The first actual offer on every outer interval

Both side families are constructed before the first depth assignment.
The threshold dominates the reciprocal of P(E x) and is fixed before
the more stringent motion tolerance. The common offer includes a
nonempty finite index set of bounded prime ideals even if no row is
ultimately assigned to one of them.
-/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_arch sites_fin)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 1100000
set_option maxRecDepth 4100
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def loss : ℝ := 1/2^40
def tolerance (x : ℕ) := ((jump 10000 x:ℕ):ℝ)⁻¹
def clock (x : ℕ) := jump 630000 x
def limit (x : ℕ) := jump 620008 (jump 10000 x)
abbrev Offer (T : Table Ground) (x : ℕ) :=
  Regular.Offer T (jump 620000) x (limit x) loss (Regular.mark x) (tolerance x)

variable {T : Table Ground} {x : ℕ}

theorem enters (x : ℕ) : x ≤ clock x := (jump 630000).grows _
theorem exits (x : ℕ) : horizon (clock x) ≤ out x :=
  jump_comp (by decide : 400000 < 800000) (by decide : 630000 < 800000)
theorem limit_clock (x : ℕ) : limit x ≤ clock x :=
  jump_comp (by decide : 620008 < 630000) (by decide : 10000 < 630000)

theorem long (h : Outer x) : limit x ≤ actionDepth :=
  (limit_clock x).trans (((jump 400000).grows _).trans
    ((exits x).trans ((out_next h.2).trans (budgetAt_le (by decide : 800003 ≤ 999997)))))

theorem loss_small (h : Outer x) : (x:ℝ)⁻¹ ≤ loss := by
  have hi : (2:ℝ)^40 ≤ x := by
    exact_mod_cast ((show 2^40 ≤ 2^816 by decide +kernel).trans
      (primeP_large.le.trans h.large))
  exact (inv_anti₀ (by positivity) hi).trans_eq (by rw [loss,one_div])

theorem obtain_offer (core : Core T) (h : Outer x) : Nonempty (Offer T x) :=
  Regular.ordered 620000 core h.large le_rfl ((jump 10000).grows x)
    (loss_small h) (by norm_num [loss]) le_rfl (long h)

theorem level (h : Outer x) : 0 < Regular.level x loss ∧ Regular.level x loss ≤ 1 ∧
    (P (E x):ℝ)⁻¹ ≤ Regular.level x loss :=
  Regular.level_bound h.large (loss_small h) (by norm_num [loss])

/-- A prime above 2 fits under the recorded norm bound. -/
theorem small_prime (big : primeP ≤ x) : (primeList Ground (E x)).Nonempty := by
  let a : 𝓞 Ground := ↑(2:ℕ)
  let I := Ideal.span ({a} : Set (𝓞 Ground))
  have eq : Ideal.absNorm I = 2 ^ dimD := by
    rw [show I = Ideal.span ({((2:ℕ):𝓞 Ground)} : Set _) from rfl,
      Ideal.absNorm_span_natCast,RingOfIntegers.rank,ground_dim]
  have pos : 0 < dimD := by rw [← ground_dim]; exact Module.finrank_pos
  have lower : 1 < Ideal.absNorm I := by
    rw [eq]
    exact one_lt_pow₀ (by decide) pos.ne'
  have ne : I ≠ ⊤ := by intro e; rw [e,Ideal.absNorm_top] at lower; omega
  obtain ⟨m,hm,inc⟩ := Ideal.exists_le_maximal I ne
  have nz : m ≠ ⊥ := by
    intro e
    have z := (Ideal.span_singleton_eq_bot (x:=a)).mp (le_bot_iff.mp (inc.trans e.le))
    norm_num [a] at z
  let v : PrimeOf Ground := ⟨m,hm.isPrime,nz⟩
  have bounded : Ideal.absNorm m ≤ Ideal.absNorm I :=
    Nat.le_of_dvd (zero_lt_one.trans lower) (Ideal.absNorm_dvd_absNorm_of_le inc)
  have h := primeP_prime.two_le.trans big
  have power : 2^dimD ≤ E x := ((Within.start h h).pow (dimWithin big)).pay h
  exact ⟨v,mem_primeList.mpr (bounded.trans (eq.le.trans power))⟩

def labels (o : Offer T x) := primeList Ground (E o.s)

theorem labels_nonempty (o : Offer T x) : Nonempty ↥(labels o) :=
  (small_prime o.big).to_subtype

theorem seed (o : Offer T x) : E o.s ≤ clock x :=
  (o.earlier 0).trans (((jump 620000).grows _).trans
    ((o.cost 0).trans (limit_clock _)))

theorem size (o : Offer T x) : Fintype.card ↥(labels o) ≤ first (clock x) := by
  rw [Fintype.card_coe]
  exact (support_count_le_E o.big (E.grows _) (P.grows _)).trans
    ((E.mono (seed o)).trans (E_le_jump _ _))

theorem heights (o : Offer T x) (v : ↥(labels o)) :
    Ideal.absNorm v.val.asIdeal ≤ first (clock x) :=
  (mem_primeList.mp v.property).trans ((seed o).trans (first_ge _))

#print axioms obtain_offer
#print axioms level
#print axioms small_prime
#print axioms size
end ConcreteF.Windows.Initial

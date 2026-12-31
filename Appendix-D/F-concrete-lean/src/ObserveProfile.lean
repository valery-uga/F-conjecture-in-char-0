import ObserveTrial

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

structure Chart (T : Table Ground) where
  linear : Bool
  starred : Bool
  v : AllPlaces Ground
  g : Posn Ground
  x : Fin 3 → RatFunc Ground
  f : T.Point → ℝ
  finite : FiniteVec T f

abbrev Slot := Fin 3 × Fin 4

namespace Chart
variable (C : Chart T)
def indicator (j : Slot) := bit T (C.g (C.x j.1)) j.2
def tuple (j : Slot) := C.f * C.indicator j

theorem ind_bound (j : Slot) (u : T.Point) : |C.indicator j u| ≤ 1 := by
  rw [indicator,bit,abs_of_nonneg (flag_nn _)]
  exact flag_le _

theorem tuple_size : familySq T (fun _ => 1) C.tuple ≤ 12 * sqNorm T C.f := by
  simp only [familySq,wgt,one_mul]
  have h (j) : sqNorm T (C.tuple j) ≤ sqNorm T C.f := by
    rw [←rootNorm_sq,←rootNorm_sq]
    exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mul_bound T C.finite (C.ind_bound j)) 2
  refine (Finset.sum_le_sum fun j _ => h j).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Slot]

def allowed (s : Schedule N) (δ : ℝ) :=
  s.moves T C.g C.linear C.starred C.v C.f δ ∧ ∀ i < N,
    small omegaK (s.D i) C.g ∧ C.v ∈ sites (s.B (i+1)) ∧
    ∀ j, Anchor C.linear (s.B (i+1)) (C.x j)

def support (s : Schedule N) (i : ℕ) := s.ladder.inner i C.linear C.v
def tests (s : Schedule N) (i : ℕ) := s.ladder.tests i C.linear C.v
def action (h : RatFunc Ground) := translateAt C.g h

structure Profile (s : Schedule N) (i : ℕ) (r : ℝ) where
  q : ↥(C.support s i) → ℝ
  law : IsLaw q
  motion : C.allowed s r
  stable : ∀ y ∈ C.tests s i, ∀ j,
    let Y := avgShift T q (fun a => C.action a.val) (C.tuple j)
    rootNorm T (shift T (C.action y) Y - Y) ≤ 2*r

variable {C} {s : Schedule N} {i : ℕ} {r : ℝ}

theorem allowed.raise (h : C.allowed s δ) (le : δ ≤ r) : C.allowed s r :=
  ⟨fun n hn y a b => (h.1 n hn y a b).trans le,h.2⟩

theorem Profile.drift (p : C.Profile s i r) (hi : i < N) {a : RatFunc Ground}
    (ha : a ∈ C.tests s i) : rootNorm T (shift T (C.action a) C.f - C.f) ≤ r :=
  p.motion.1.translation_test hi ha (p.motion.2 i hi).1

def Profile.freq (p : C.Profile s i r) (j : Slot) :=
  avgShift T p.q (fun a => C.action a.val) (C.indicator j)

theorem Profile.freq_drift (p : C.Profile s i r) (hi : i < N) {a : RatFunc Ground}
    (ha : a ∈ C.tests s i) (j : Slot) :
    rootNorm T (C.f * (shift T (C.action a) (p.freq j) - p.freq j)) ≤ 5*r :=
  profile_bound T p.law (fun a => C.action a.val) C.finite _ (C.ind_bound j) _
    (fun u => p.drift hi (s.ladder.sub hi u.property)) (p.drift hi ha) (p.stable a ha j)

#print axioms Profile.freq_drift
end Chart
end ConcreteF.Windows.Observe

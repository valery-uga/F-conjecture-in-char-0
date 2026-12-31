import SignedCutTable
import VecClipDisjointDefs

/-!
# Selection from signed place vectors

The arithmetic and averaging stages supply norms and movements on
the listed motions. A comparison test is required for each cut with
its complement. All parameter choices below are independent of the size
of the place set. The output is the absolute value of the common average
at each singleton.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {k : Type*} [Field k] (T : Table k) {S A : Type*} [Fintype S] [Fintype A]

/-- The scalar conditions on the chosen tolerances. -/
structure Rates (τ L u ε ξ δ η : ℝ) : Prop where
  ht : 0 < τ
  hL : 1 ≤ L
  hu : 0 < u
  hd : 0 < δ
  hd1 : δ ≤ 1
  many : 64 ≤ L*δ*τ^2
  small : 128*(1+L)*ε ≤ δ*τ^2
  he : 0 ≤ ε
  eh : 10^5 * ε ≤ u*τ*δ
  hx : 0 ≤ ξ
  xh : 10*ξ ≤ τ/(2*L)*δ
  final : 20*ε ≤ η

/-- Input from the two arithmetic energies, and a witness for the ambient
translation window. The dilation tests are used in obtaining the common average. -/
structure Input (b g : T.Point → ℝ) (c : S → T.Point → ℝ) (ξ : ℝ) : Prop where
  fb : FiniteVec T b
  fg : FiniteVec T g
  fc : ∀ j, FiniteVec T (c j)
  nb : 0 ≤ b
  ng : 0 ≤ g
  bb : rootNorm T b ≤ 1
  bg : rootNorm T g ≤ 1
  err : rootNorm T (b - ∑ j, c j) ≤ ξ
  size : ∑ j, sqNorm T (c j) ≤ 1
  cuts : ∀ C, rootNorm T (part T c C) ≤ 1

/-- An upper bound on every displacement in one finite list. -/
def Moves (f : T.Point → ℝ) (P : Finset (Posn k)) (d : ℝ) :=
  ∀ a ∈ P, rootNorm T (shift T a f - f) ≤ d

/-- Error requirements supplied by averaging and contraction. -/
structure Tested (b g : T.Point → ℝ) (c : S → T.Point → ℝ)
    (q : A → ℝ) (s : A → Posn k) (sing : S → Finset (Posn k))
    (requests : Cut S → Finset (Posn k)) (ε : ℝ) : Prop where
  dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ 2*ε
  db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s b)-avgShift T q s b) ≤ 2*ε
  single : ∃ r : S → ℝ, (∑ j, (r j)^2) ≤ (20*ε)^2 ∧
    ∀ j, Moves T (avgShift T q s (c j)) (sing j) (r j)
  cut : ∃ d : Cut S → ℝ, (𝔼 C, d C ^ 2) ≤ (15 * ε)^2 ∧
    ∀ C, Moves T (avgShift T q s (part T c C)) (requests C) (d C)

/-- Coverage, size and simultaneous square-summed movement of the witnesses. -/
structure Result (E : T.Active → Prop) (b g : T.Point → ℝ)
    (y : S → T.Point → ℝ) (sing : S → Finset (Posn k)) (τ level δ η : ℝ) : Prop where
  finite : ∀ j, FiniteVec T (y j)
  pos : ∀ j, 0 ≤ y j
  size : ∑ j, sqNorm T (y j) ≤ 1
  motion : ∃ r : S → ℝ, (∑ j, (r j)^2) ≤ η^2 ∧ ∀ j, Moves T (y j) (sing j) (r j)
  cover : mass T.wt (fun i => E i ∧ τ ≤ atCore T b i ∧ τ ≤ atCore T g i ∧
      ¬∃ j, level ≤ atCore T (y j) i) < δ

variable {q : A → ℝ} {b g : T.Point → ℝ} {c : S → T.Point → ℝ}
    {s : A → Posn k} {sing : S → Finset (Posn k)}
    {requests : Cut S → Finset (Posn k)}
    {τ L u ε ξ δ η : ℝ} {E : T.Active → Prop}

theorem conflict_of_tests (hq : IsLaw q) (a : Input T b g c ξ)
    (test : ∀ C, DisjointTest T E (requests C) (requests (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u)
    {d : Cut S → ℝ}
    (move : ∀ C, Moves T (avgShift T q s (part T c C)) (requests C) (d C))
    (C : Cut S) (hC : d C ≤ u) (hO : d (complementCut C) ≤ u) :
    mass T.wt (fun i => E i ∧
      τ/(2*L)/32 ≤ |avgShift T q s (part T c C) (row T T.core i)| ∧
      τ/(2*L)/32 ≤ |avgShift T q s (part T c (complementCut C)) (row T T.core i)|)
        ≤ δ/10^6 := by
  let f (A : Cut S) := avgShift T q s (part T c A)
  have fin (A : Cut S) : FiniteVec T (f A) := finiteVec_avgShift T q s (finite_part T a.fc A)
  have size (A : Cut S) : rootNorm T |f A| ≤ 1 := by
    rw [rootNorm_abs]
    exact (rootNorm_mix_shift_le T hq s (finite_part T a.fc A)).trans (a.cuts A)
  have mv (A : Cut S) (le : d A ≤ u) : Moves T |f A| (requests A) u :=
    fun p hp => (abs_drift T (fin A) p).trans ((move A p hp).trans le)
  exact test C |f C| |f (complementCut C)| (fin _).abs (fin _).abs (abs_nonneg _)
    (abs_nonneg _) (size _) (size _) (mv _ hC) (mv _ hO)

/-- Finite version of Note I §5 with a common averaging law q. -/
theorem single_place (rates : Rates τ L u ε ξ δ η) (a : Input T b g c ξ)
    (hq : IsLaw q) (tests : Tested T b g c q s sing requests ε)
    (sep : ∀ C, DisjointTest T E (requests C) (requests (complementCut C))
      (τ/(2*L)/32) (δ/10^6) u) :
    Result T E b g (fun j => |avgShift T q s (c j)|) sing τ (τ/(2*L)/32) δ η := by
  have fin (j : S) := finiteVec_avgShift T q s (a.fc j)
  refine ⟨fun j => (fin j).abs, fun _ => abs_nonneg _, total_size T hq s a.fc a.size, ?_, ?_⟩
  · obtain ⟨r,hr,mv⟩ := tests.single
    have pos := rates.he
    exact ⟨r,hr.trans (pow_le_pow_left₀ (by positivity) rates.final 2),
      fun j t h => (abs_drift T (fin j) t).trans (mv j t h)⟩
  · obtain ⟨d,hd,mv⟩ := tests.cut
    have step := on_table T hq s E a.fb a.fg a.fc a.nb a.ng a.bb a.bg rates.ht rates.hL
      rates.hu rates.hd rates.hd1 rates.many rates.small rates.he rates.eh rates.hx rates.xh
      tests.dg tests.db a.err d hd (conflict_of_tests T hq a sep mv)
    refine lt_of_le_of_lt (mass_mono T.wt_nn ?_) step
    rintro i ⟨hE,hb,hg,hn⟩
    exact ⟨hE,hb,hg,fun j => lt_of_not_ge (fun hj => hn ⟨j,hj⟩)⟩

#print axioms single_place
end ConcreteF.TriEnergy.Signed

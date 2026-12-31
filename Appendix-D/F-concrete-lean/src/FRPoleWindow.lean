import FRPoleBudget
import SignedCutWindow

/-!
# Obtaining all required return parameters from one finite window

The input here is a witness on the actual additive window at each
horizontal triangle. CRT avoidance provides as many distinct parameters
as the analytic argument requires. Their differences and every probe
p+(s_i-s_j)u have controlled arithmetic depth.
-/

open scoped Classical NumberField
open NumberField RationalSections RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed ConcreteF.Physical
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF

namespace TriEnergy.Signed

/-- A complete arithmetic window contains more than P(x) distinct shifts.
The proof uses a single forbidden set in the avoidance theorem. -/
theorem many_shifts {x e : ℕ} (h : primeP ≤ x) (pos : 0 < e) (ep : e ≤ P x)
    (S : Places) (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x) :
    P x < (addWin S (e:ℝ)⁻¹ (E x)).card := by
  by_contra! small
  obtain ⟨y,avoid,hy,hit⟩ := CRT.weak_step h le_rfl pos ep S cap (fun _ => 0)
    (fun _ _ => by rw [map_zero]; exact opSet_zero _ _) _ small
  apply avoid
  apply mem_addWin.mpr
  refine ⟨hy,?_⟩
  intro v hv
  simpa only [sub_zero] using (hit v hv).le

end TriEnergy.Signed

namespace Table
variable (T : Table Ground)

/-- A finite-window witness for translation by multiples of u.
The event U may be cut down further without changing the witness. -/
def TranslationWindow (x : ℕ) (U : T.Active → Prop) (u : RatFunc Ground) (b : ℝ) : Prop :=
  ∃ (σ : ℝ) (f : T.Point → ℝ) (S : Places) (e : ℕ),
    0 < σ ∧ FiniteVec T f ∧ rootNorm T f ≤ 1 ∧
    16 ≤ (P x : ℝ) * (σ^2 * b^2) ∧ 0 < e ∧ e ≤ P x ∧
    (∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x) ∧
    (∀ s ∈ addWin S (e:ℝ)⁻¹ (E x), rootNorm T (shift T (rayAction u s) f - f) ≤ σ*b/4) ∧
    mass T.wt (fun i => U i ∧ f (row T T.core i) < σ) ≤ b

variable {T}

theorem TranslationWindow.subset {x : ℕ} {U V : T.Active → Prop} {u : RatFunc Ground}
    {b : ℝ} (f : T.TranslationWindow x U u b) (inc : ∀ i, V i → U i) :
    T.TranslationWindow x V u b := by
  obtain ⟨σ,g,S,e,p,fin,norm,len,pos,ep,cap,motion,mass⟩ := f
  exact ⟨σ,g,S,e,p,fin,norm,len,pos,ep,cap,motion,
    (mass_mono T.wt_nn (fun i a => ⟨inc i a.1,a.2⟩)).trans mass⟩

theorem horizontal_of_window {x n : ℕ} {p u w : RatFunc Ground} {b : ℝ}
    {U : T.Active → Prop} (h : primeP ≤ x) (room : E x + 3 ≤ n)
    (hp : p ∈ opSet omegaK (x+1)) (hu : u ∈ opSet omegaK (x+1))
    (win : T.TranslationWindow x (fun i => U i ∧ seen {p,p+u,p+w} (T.colors i)) u b) :
    T.HorizontalAt U b p u w (opSet omegaK n) := by
  obtain ⟨σ,f,S,e,pos,fin,norm,len,nz,ep,cap,motion,miss⟩ := win
  let B := addWin S (e:ℝ)⁻¹ (E x)
  let j := (Fintype.equivFin (↥B)).symm
  let s : Fin (Fintype.card ↥B) → Ground := fun i => (j i).val
  have mem (i) : s i ∈ B := (j i).property
  have bound (i) : RatFunc.C (s i) ∈ opSet omegaK (E x) := (mem_addWin.mp (mem i)).1
  have card : P x ≤ Fintype.card ↥B := by
    rw [Fintype.card_coe]
    exact (many_shifts h nz ep S cap).le
  refine ⟨σ,f,_,s,pos,fin,?_,?_,Subtype.val_injective.comp j.injective,?_,
    fun i => motion _ (mem i),?_⟩
  · rw [← rootNorm_sq]
    simpa using pow_le_pow_left₀ (rootNorm_nn T f) norm 2
  · exact len.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · intro a b _
    rw [map_sub]
    have gx := E.grows x
    exact opSet_mono omegaK room (opSet_add (opSet_mono _ (by omega) hp)
      (opSet_mul (opSet_sub (bound a) (bound b)) (opSet_mono _ (by omega) hu)))
  exact (mass_mono T.wt_nn (fun i a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩)).trans miss

def WindowFamily (T : Table Ground) (x : ℕ) (U : T.Active → Prop) (b : ℝ) : Prop :=
  ∀ (p : Ground) (u w : RatFunc Ground),
    RatFunc.C p ∈ opSet omegaK (x+1) → u ∈ opSet omegaK (x+1) →
    w ∈ opSet omegaK (x+1) → u ≠ 0 → w ≠ 0 → isSection w →
    (∃ a c : Ground, a ≠ 0 ∧ w / u = RatFunc.C a * (RatFunc.X - RatFunc.C c)) →
    T.TranslationWindow x (fun i => U i ∧
      seen {RatFunc.C p,RatFunc.C p+u,RatFunc.C p+w} (T.colors i)) u b

def checkLoss (V R A C : Type*) [Fintype V] [Fintype R] [Fintype A] [Fintype C] : ℝ :=
  perPlace V / (8*((Fintype.card (Check R A C) : ℝ)+1))

private theorem fits {R A C : Type*} [Fintype R] [Fintype A] [Fintype C] (m : ℕ) :
    m ≤ shiftDepth m R A C := by unfold shiftDepth; omega

private theorem triangle_labels {x a : ℕ} {D : PolePair Ground}
    (fit : a+11 ≤ x) (hb : PolePair.Bounded omegaK (a+5) D) (i : Bool) :
    RatFunc.C (D.center i) ∈ opSet omegaK (x+1) ∧ D.u i ∈ opSet omegaK (x+1) ∧
    D.w i ∈ opSet omegaK (x+1) :=
  ⟨opSet_mono _ (by omega) (hb.p i),
    opSet_mono _ (by omega) (hb.direction i),
    opSet_mono _ (by omega) (hb.tangent i)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem trials_of_window {V A C O : Type*} [Fintype V] [Fintype A] [CommRing A]
    [Fintype C] [CommRing O]
    {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)] [∀ v, Nontrivial (R v)]
    {L : ∀ v, QuotientLift O Ground (R v)} {π : ∀ v, A →+* R v}
    {u : A → Ground} {d : C → Ground} {c : ∀ v, C → R v} {ξ : V → Ground}
    {U : V → T.Active → Prop} {x n m : ℕ}
    (le : primeP ≤ m) (room : ∀ v, shiftDepth m (R v) A C + 11 ≤ x)
    (later : E x + 3 ≤ n)
    (hl : ∀ v, (L v).SmallLifts omegaK m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet omegaK m) (hd : ∀ i, RatFunc.C (d i) ∈ opSet omegaK m)
    (off : ∀ v, ValidPeriodOffset (L v) (π v) u d (c v) (ξ v))
    (supply : ∀ v, T.WindowFamily x (U v) (checkLoss V (R v) A C))
    (t : C) (ne : ∀ z, d t - endpoint Ground z ≠ 0) :
    PoleTrials T omegaK (fun _ => n)
      (fun v => fromLifts (L v) (π v) u d (c v)) u d ξ t U := by
  intro v q
  let D := (fromLifts (L v) (π v) u d (c v)).pair u d (ξ v) t q
  let i := q.2.2.2
  have fit := room v
  have hb : PolePair.Bounded omegaK (shiftDepth m (R v) A C + 5) D :=
    pair_bounded (hl v) hu hd (off v) t q
  have l := le.trans ((fits (R := R v) (A := A) (C := C) m).trans
    ((Nat.le_add_right _ 11).trans fit))
  obtain ⟨hp,hdU,hw⟩ := triangle_labels fit hb i
  have reg : D.Regular := pair_regular ne (off v).choose_spec.2.2.2.1 q
  obtain ⟨zu,zw,sec,r,hr,eq⟩ := reg.horizontal i
  exact horizontal_of_window l later hp hdU (supply v _ _ _ hp hdU hw zu zw sec ⟨r,D.c,hr,eq⟩)

end Table

namespace Scales
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (Q : Scales) (T : Table Ground)

def periodLoss (v : Q.V) : ℝ := Table.checkLoss Q.V (Q.R' v) Q.Constants Q.PoleArguments

/-- No period identities or pole colors enter this premise. -/
def WindowRays (x : ℕ) (U : Q.V → T.Active → Prop) : Prop :=
  ∀ v, T.WindowFamily x (U v) (Q.periodLoss v)

variable {T}

theorem rays_of_window {x n : ℕ} {ξ : Q.V → Ground} {U : Q.V → T.Active → Prop}
    (room : Q.PoleRoom x) (later : E x + 3 ≤ n)
    (off : JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ)
    (supply : Q.WindowRays T x U) (a : Q.Draw) (t : TripleIndex) :
    Q.RayInputs T n ξ a t U := by
  have big : primeP ≤ Q.periodDepth := Q.big.trans
    ((Nat.le_add_right Q.d 8).trans (le_max_left _ _))
  exact Table.trials_of_window (L := Q.L') (π := Pi.evalRingHom Q.R')
    (u := poleLift Q.G') (d := poleArgument Q.G Q.L zetaO) (c := poleC Q.G Q.L Q.L' zetaO)
    (U := U) (ξ := ξ) big room.depth later Q.for_period_base Q.for_period_constants
    Q.for_period_pole off supply (t,a) (Q.period_ne (t,a))

#print axioms rays_of_window
end Scales

#print axioms TriEnergy.Signed.many_shifts
#print axioms Table.horizontal_of_window
end ConcreteF

import FRPoleVector
import FRPoleEvent
import VecBasic

/-!
# Excluding a horizontal triangle under a supporting-side test

The analytic input HorizontalAt records the precise instance of Note M,
§5 used here. There is no hypothesis of stationarity of the weights and no
requirement that the event itself be almost invariant. We show directly
that on this triangle the absent colors make the translates disjoint.
-/

open scoped Classical
open ConcreteF.Motions ConcreteF.Final ConcreteF.TriEnergy ConcreteF.SecondChart
open RationalSections.LabelHeight RationalSections.Compactness
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k] (T : Table k)

def rayAction (u : RatFunc k) (s : k) : Posn k := translation (C s * u)

/-- One finite test of almost invariance along u. The support of f
can be on additional positions of the table. The probe set S includes
the pairwise differences used in the disjointness step. -/
def HorizontalAt (E : T.Active → Prop) (b : ℝ)
    (p u w : RatFunc k) (S : Finset (RatFunc k)) : Prop :=
  ∃ (σ : ℝ) (f : T.Point → ℝ) (n : ℕ) (s : Fin n → k),
    0 < σ ∧ FiniteVec T f ∧ sqNorm T f ≤ 1 ∧
    16 ≤ (n : ℝ) * (σ^2 * b^2) ∧ Function.Injective s ∧
    (∀ i j, i ≠ j → p + C (s i - s j) * u ∈ S) ∧
    (∀ i, rootNorm T (shift T (rayAction u (s i)) f - f) ≤ σ*b/4) ∧
    mass T.wt (fun i => E i ∧ seen {p,p+u,p+w} (T.colors i) ∧
      f (row T T.core i) < σ) ≤ b

variable {D : PolePair k} (j : Bool)
    {E : T.Active → Prop} {b : ℝ} {S : Finset (RatFunc k)}

/-- The contribution of one possible center on one comparison. -/
def rayEvent (E : T.Active → Prop) (D : PolePair k) (j : Bool)
    (S : Finset (RatFunc k)) (i : T.Active) : Prop :=
  E i ∧ D.Obstruction j (T.colors i) ∧ MissingOn D.c S (T.colors i)

def namedRay (E : T.Active → Prop) (D : PolePair k) (j : Bool)
    (S : Finset (RatFunc k)) (c : Fin 4) (i : T.Active) : Prop :=
  T.rayEvent E D j S i ∧ T.colors i (C (D.center j)) = c

theorem ray_disjoint (c : Fin 4) {A : Type*} (h : D.Regular)
    (s : A → k) (inj : Function.Injective s)
    (inc : ∀ a b, a ≠ b → D.ray j (s a - s b) ∈ S) :
    T.distributed (fun a => rayAction (D.u j) (s a)) (T.namedRay E D j S c) := by
  intro a b i l hi hl eq
  by_contra ne
  let r := C (D.center j) - C (s b) * D.u j
  have e := congrArg (fun z => T.read z r) eq
  simp only [read_pull] at e
  change T.colors i (C (s a) * D.u j + r) = T.colors l (C (s b) * D.u j + r) at e
  have left : C (s a) * D.u j + r = D.ray j (s a - s b) := by
    rw [PolePair.ray,map_sub]
    unfold r
    ring
  have right : C (s b) * D.u j + r = C (D.center j) := by unfold r; abel
  rw [left,right] at e
  have forbidden := hi.1.2.2 _ (inc a b ne) (D.ray_in j _)
    (h.ray_varies j (sub_ne_zero.mpr (inj.ne ne)))
  have same := e.trans (hl.2.trans hi.2.symm)
  rcases hi.1.2.1.1 with a|a
  · exact forbidden.1 (same.trans a)
  exact forbidden.2 (same.trans a)

/-- Weighted estimate for a single named horizontal triangle with all
the prescribed absences on its ray of nonconstant pole labels. -/
theorem namedRay_mass (c : Fin 4) (h : D.Regular) (pos : 0 < b) (le : b ≤ 1)
    (input : T.HorizontalAt E b (C (D.center j)) (D.u j) (D.w j) S) :
    mass T.wt (T.namedRay E D j S c) ≤ 2*b := by
  obtain ⟨σ,f,n,s,hs,hf,norm,many,inj,inc,drift,miss⟩ := input
  refine T.disjoint_cover _ f hf.sq_summable norm _
    (T.ray_disjoint j c h s inj inc) hs pos le ?_ ?_ ?_
  · simpa only [Fintype.card_fin] using many
  · intro i
    rw [← rootNorm_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (drift i) _
  refine le_trans (mass_mono T.wt_nn ?_) miss
  rintro i ⟨⟨⟨ei,obs,_⟩,_⟩,small⟩
  refine ⟨ei,?_,small⟩
  simp only [PolePair.u,PolePair.w,add_sub_cancel]
  exact obs.2

/-- Sum over the color of the fixed center. The four-color split is
made before invoking the disjointness argument. -/
theorem ray_mass (h : D.Regular) (pos : 0 < b) (le : b ≤ 1)
    (input : T.HorizontalAt E b (C (D.center j)) (D.u j) (D.w j) S) :
    mass T.wt (T.rayEvent E D j S) ≤ 8*b := by
  refine le_trans (Odd.finite_union T.wt T.wt_nn _ (T.namedRay E D j S)
    (fun _ e => ⟨_,e,rfl⟩)) ?_
  refine le_trans (Finset.sum_le_sum (fun c _ => T.namedRay_mass j c h pos le input)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

#print axioms ray_disjoint
#print axioms namedRay_mass
#print axioms ray_mass
end ConcreteF.Table

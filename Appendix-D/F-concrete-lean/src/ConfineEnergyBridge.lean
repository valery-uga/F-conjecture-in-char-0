import ConfineEnergyLift
import VecTreePair

/-! # Applying the finite arithmetic experiment to two point-dilation actions -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree ConcreteF.TwoCenter
noncomputable section
namespace ConcreteF.Confine

variable {k J : Type*} [Field k] {x y z u l : RatFunc k} {w : k} {t α : ℝ}
    {d e : ℕ} {p : Paint} (T : Table k) {W : T.Active → Prop} {o : Offer kˣ J}

def centers (y z : RatFunc k) : Fin 2 → RatFunc k := ![y,z]
def hom (y z : RatFunc k) (i : Fin 2) := dilHom (centers y z i)

def testEnergy (y z : RatFunc k) (q : ScalarLaw w e t) (f : Vectors T (Fin 2)) :=
  wgt pairWeight (fun i => Confine.energy T q.p Subtype.val (centers y z i) (f i))

abbrev RowInput (T : Table k) (o : Offer kˣ J) (w : k) (e : ℕ) (t : ℝ) :=
  RowArithmetic T pairWeight (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) o w e t 1

theorem transfer [CharZero k] (y z : RatFunc k) (arith : RowInput T o w e t) :
    Arithmetic T (hom y z) pairWeight o t 1
      (fun q : ScalarLaw w e t => testEnergy T y z q) := by
  intro f hf size σ hs hs1 tests
  have em : Nonempty (∀ i : Fin 2, Embedding (centers y z i)) :=
    ⟨fun i => Classical.choice (embedding (centers y z i))⟩
  obtain ⟨m⟩ := em
  let g := fun i => (m i).lift T (f i)
  have hg (i) : FiniteVec T (g i) := (m i).finite T (hf i)
  have unit : familySq T pairWeight g ≤ 1 :=
    (wgt_congr pairWeight (fun i => (m i).norm T (f i))).trans_le size
  let R := action (fun _ : Fin 2 => (0:k)) (fun _ => 0)
  have control (j : J) : ∃ p : ↥(o.lists j) → ℝ, IsLaw p ∧
      familySq T pairWeight (average T R p Subtype.val g) ≤ σ := by
    obtain ⟨a,b,c⟩ := tests j
    refine ⟨a,b,le_trans ?_ c⟩
    apply le_of_eq
    exact wgt_congr pairWeight fun i => (m i).shift_norm T a Subtype.val (f i)
  obtain ⟨q,hq⟩ := arith g hg unit σ hs hs1 control
  refine ⟨q,le_trans ?_ hq⟩
  apply le_of_eq
  dsimp only [testEnergy,rowTest,Tree.energy]
  refine wgt_congr pairWeight fun i => ?_
  exact ((m i).energy_eq T q.p Subtype.val (f i)).symm.trans
    (pairEnergy_eq T q.law Subtype.val 0 0 (g i))

theorem size_bound (test : T.tests w d)
    (hl : l ≠ 0) (px : x ∈ sectionPlane u l) (py : y ∈ sectionPlane u l)
    (pz : z ∈ sectionPlane u l)
    (hx : x ∈ opSet w e) (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (lim : e ≤ d) (sub : ∀ i, W i → named T w e p x y z i) :
    mass T.wt W ≤ 1 := by
  let pts : Fin 3 → RatFunc k := ![x,y,z]
  have small (i) : pts i ∈ opSet w d := opSet_mono w lim
    (by fin_cases i; exact hx; exact hy; exact hz)
  have pl : inPlane pts := ⟨u,l,hl,by intro i; fin_cases i; exact px; exact py; exact pz⟩
  have a := (Stars.paint_law (T.law test) p).triple T.wt_nn pts small pl (by simp)
  refine le_trans (mass_mono T.wt_nn ?_) a
  intro i hi
  obtain ⟨a,b,c,_⟩ := sub i hi
  exact ⟨⟨0,a⟩,⟨1,b⟩,⟨2,c⟩⟩

theorem test_lower (test : T.tests w d) (expanded : (T.expand w d).card ≤ 2*T.core.card)
    (hl : l ≠ 0) (px : x ∈ sectionPlane u l) (py : y ∈ sectionPlane u l)
    (pz : z ∈ sectionPlane u l)
    (hx : x ∈ opSet w e) (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (lim : e+4 ≤ d) (ha : 0 < α) (ha1 : α ≤ 1)
    (small : t ≤ (α^3/2^15)/1024) (q : ScalarLaw w e t)
    (sub : ∀ i, W i → named T w e p x y z i) (hw : α ≤ mass T.wt W) :
    α^3/2^15 ≤ testEnergy T y z q (fun _ => indicator T W) := by
  have a : t ≤ 1/64 := by linarith only [small,pow_le_one₀ ha.le ha1 (n := 3)]
  have h := weighted T test expanded hl px py pz hx hy hz q.law
    (fun i => (q.atom i).trans a) Subtype.val Subtype.val_injective q.small lim ha ha1 sub hw
  rw [testEnergy,wgt,Fin.sum_univ_two]
  simp only [pairWeight,centers,Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith only [h]

#print axioms transfer
#print axioms test_lower
end ConcreteF.Confine

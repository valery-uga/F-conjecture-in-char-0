import ChildParent
import ChildRoom
import InvariantScale

/-!
# Horizontal side of the normalized triangle

A confined pair of endpoint colors in the child would give a witness
invariant under base dilations. The parent transformation is precisely
a dilation about the original side, ruled out on the regular event.
The color and density calculations here use the original table.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Windows ConcreteF.TriEnergy
open ConcreteF.SecondChart (Good Bdd gT pole)
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 1300000
set_option maxRecDepth 4100
attribute [local irreducible] ConcreteF.primeP

def sampleN : ℕ := 2^50
def baseThreshold := 1/(16*(sampleN:ℝ)^4)
def baseDepth (u : ℕ) := E (P (jump 100 u))

theorem samples_big : 2048 ≤ sampleN := by decide
theorem samples_le {u : ℕ} (big : primeP ≤ u) : sampleN ≤ jump 100 u :=
  (by decide +kernel : 2^50 ≤ 2^816).trans (primeP_large.le.trans (big.trans ((jump 100).grows _)))

theorem baseThreshold_le : baseThreshold ≤ 1 := by norm_num [baseThreshold,sampleN]
theorem baseThreshold_ge {u : ℕ} (big : primeP ≤ u) : (u:ℝ)⁻¹ ≤ baseThreshold := by
  have h : (2:ℝ)^204 ≤ u := by exact_mod_cast
    ((show 2^204 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans big))
  exact (inv_anti₀ (by positivity) h).trans (by norm_num [baseThreshold,sampleN])

def colorCase (T : Table Ground) (m : Posn Ground) (D : ℕ) (p : Paint) (i : T.Active) :=
  p.val (T.colors i (m RatFunc.X)) = 1 ∧
  p.val (T.colors i (m 0)) = 2 ∧ p.val (T.colors i (m 1)) = 3 ∧
  ∀ R ∈ plane D, nonconstant R →
    p.val (T.colors i (m R)) ≠ 2 ∧ p.val (T.colors i (m R)) ≠ 3

def Invariant (T : Table Ground) (m : Posn Ground) (u : ℕ) :=
  ∀ p : Paint, ∃ f : T.Point → ℝ, JointWindow.UnitVector T f ∧
    mass T.wt (fun i => colorCase T m (baseDepth u) p i ∧
      f (row T T.core i) < baseThreshold) ≤ loss/2 ∧
    ∀ (c : Ground) (r : Groundˣ), RatFunc.C c ∈ opSet omegaK (jump 100 u) →
      RatFunc.C r.val ∈ opSet omegaK (jump 100 u) →
      rootNorm T (shift T (m * base c r * m⁻¹) f - f) ≤ (jump 100 u:ℝ)⁻¹

variable {T : Table Ground} {u D : ℕ} {x y z : Pt Ground}

theorem horizontal_named (core : Core T) (big : primeP ≤ u) (room : jump 100 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (inv : Invariant T (gT h) u) (p : Paint) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      colorCase T (gT h) (baseDepth u) p i) ≤ loss/2 + loss := by
  obtain ⟨f,hf,miss,motion⟩ := inv p
  have cm := opSet_mono _ ((show u+3 ≤ u+5 by omega).trans (cheap_chart big))
    (SecondChart.pole_mem hx hy hz)
  have ex := Windows.Invariant.scaling_exclusion big (loss_low big) ltop (baseThreshold_ge big)
    baseThreshold_le core.tests core.expand room (sideM y z) (sideC y z) hf
    (fun r hr => by rw [← chart_conj h r]; exact motion _ _ cm hr)
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn miss ex)
  rintro i ⟨cert,colors⟩
  rcases lt_or_ge (f (row T T.core i)) baseThreshold with a|a
  · exact .inl ⟨colors,a⟩
  exact .inr ⟨cert,a⟩

theorem horizontal (core : Core T) (big : primeP ≤ u) (room : jump 100 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (inv : Invariant T (gT h) u) (inc : baseDepth u ≤ D) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      seen {0,1,RatFunc.X} (T.colors i ∘ gT h) ∧ ¬off (T.colors i ∘ gT h) D) ≤ 9*loss := by
  let F := fun p i => Cert (plane u) (T.colors i) ∧ colorCase T (gT h) (baseDepth u) p i
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn F).trans ?_)
  · rintro i ⟨cert,hit,no⟩
    obtain ⟨p,a,b,c⟩ := named hit
    exact ⟨p,cert,a,b,c,fun r hr nc => unpaint b c no _ (plane_mono inc hr) nc⟩
  refine (Finset.sum_le_sum (fun p _ => horizontal_named core big room h hx hy hz inv p)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have few : (Fintype.card Paint:ℝ) ≤ 6 := by exact_mod_cast Blocks.paint_card_le
  exact (mul_le_mul_of_nonneg_right few (by have := lp; positivity : 0 ≤ loss/2+loss)).trans_eq
    (by ring)

#print axioms horizontal_named
#print axioms horizontal
end ConcreteF.Child

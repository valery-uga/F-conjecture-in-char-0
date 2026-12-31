import ThirdStars
import TwoCenter

/-!
# Two representatives give three noncollinear ones at a controlled cost

For every bounded chart the estimate holds on the original core,
without a change in total volume. It applies to every weak certificate
on the list, with no prescribed choice of the second representatives.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
noncomputable section
namespace ConcreteF.Windows.Third

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {T : Table Ground} {u r t d : ℕ} {B : Finset (RatFunc Ground)}
    {o g : RatFunc Ground} {m : Posn Ground}

theorem one_choice (a : Rates u r t) (room : jump 7 u ≤ actionDepth) (core : Core T)
    (go : g ∈ opSet omegaK u) (oo : o ∈ opSet omegaK u) (ng : g ≠ 0)
    (hs : B ⊆ opSet omegaK (u+u+6)) (pl : ∀ v ∈ B, v ∈ sectionPlane o g)
    (s : Index B) : mass T.wt (failure T B (enlarged o g t) s) ≤ (r:ℝ)⁻¹ := by
  obtain ⟨p,x,x',y,z⟩ := s
  by_cases ne : x.val ≠ x'.val
  · have test := main_test a room core go oo ng hs pl x x' ne
    obtain ⟨f,f',hf,hf',sub⟩ := both a room core ng hs pl p x x' y z
    exact (mass_mono T.wt_nn sub).trans
      (TwoCenter.exclusion T (w := omegaK) (x := x.val) (h := x'.val-x.val)
        (u := r) (t := t) a.r2048 a.row test hf.finite hf'.finite hf.nn hf'.nn
        hf.norm hf'.norm hf'.upper hf.moves hf'.moves)
  have no (i : T.Active) : ¬ failure T B (enlarged o g t) (p,x,x',y,z) i :=
    fun h => ne h.2.ne
  simp only [mass,flag_false (no _),mul_zero,Finset.sum_const_zero]
  positivity

theorem by_rates (a : Rates u r t) (room : jump 7 u ≤ actionDepth) (core : Core T)
    (hm : small omegaK u m) :
    mass T.wt (missing T m u (jump 7 u)) ≤ (u:ℝ)⁻¹ := by
  obtain ⟨o,g,oo,go,ng,eq⟩ := hm.plane
  have pl := image_plane (u := u) eq
  exact in_chart a hm eq
    (on_frame a ng (image_depth hm) pl (image_count a.u100 m)
      (one_choice a room core go oo ng (image_depth hm) pl))

theorem complete (core : Core T) (hu : primeP ≤ u) (room : jump 7 u ≤ d)
    (available : d ≤ actionDepth) (hm : small omegaK u m) :
    mass T.wt (fun i => Weak (plane u) (T.colors i ∘ m) ∧
        Doubles (plane u) (T.colors i ∘ m) ∧ ¬ Cert (plane d) (T.colors i ∘ m)) ≤ (u:ℝ)⁻¹ := by
  refine le_trans (mass_mono T.wt_nn ?_)
    (by_rates (standard hu) (room.trans available) core hm)
  exact fun _ h => ⟨h.1,h.2.1, fun c => h.2.2 (c.mono (plane_mono room))⟩

theorem complete_linear (core : Core T) (hu : primeP ≤ u) (room : jump 7 u ≤ d)
    (available : d ≤ actionDepth) :
    mass T.wt (fun i => Weak (plane u) (T.colors i) ∧ Doubles (plane u) (T.colors i) ∧
      ¬ Cert (plane d) (T.colors i)) ≤ (u:ℝ)⁻¹ :=
  complete core hu room available (small.one _ _)

#print axioms one_choice
#print axioms by_rates
#print axioms complete
#print axioms complete_linear
end ConcreteF.Windows.Third

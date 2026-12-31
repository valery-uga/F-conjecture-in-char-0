import DoubleSelection
import MoveVertexSecond
import BranchCover

/-!
# Completing a positive side certificate in any bounded chart

The only remaining mass estimate in this completion is the two-ray
estimate at a singleton center, with an inactive point on each ray.
All triangle choices, pair choices, transports, and third representatives
are charged over the full lists with explicit multiplicities.
-/
open scoped Classical BigOperators
open ExplicitCurve (P)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.MoveVertex (TwoRayHyp repeats tolerance)
noncomputable section
namespace ConcreteF.Windows.Two
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {T : Table Ground} {m : Posn Ground} {u r t v d : ℕ}

abbrev Index (u : ℕ) := Paint × ↥(points u) × ↥(points u) × ↥(points u)

theorem count (hu : 100 ≤ u) : Fintype.card (Index u) * u ≤ P (P u) := by
  have s : (points u).card ≤ P u := by
    have b := Third.image_count hu (1 : Posn Ground)
    rw [Finset.card_image_of_injective _ (Equiv.injective _)] at b
    unfold plane at b
    rwa [Finset.card_image_of_injective _ sec_injective] at b
  have m := hu.trans (P.grows u)
  have h : 6 ≤ P u := by omega
  simp only [Index,Fintype.card_prod,Fintype.card_coe]
  calc
    _ ≤ (P u * (P u * (P u * P u))) * P u :=
      Nat.mul_le_mul (Nat.mul_le_mul (Blocks.paint_card_le.trans h)
        (Nat.mul_le_mul s (Nat.mul_le_mul s s))) (P.grows u)
    _ = (P u)^5 := by ring
    _ ≤ P (P u) := Row.Sc.pow_le_P m (by decide)

theorem charge (a : Third.Rates u r t) :
    (Fintype.card (Index u) : ℝ)*(r:ℝ)⁻¹ ≤ (u:ℝ)⁻¹ := by
  have up := a.big
  have rp := a.r2048
  have hp : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ hr hp,one_mul]
  exact_mod_cast (count a.u100).trans a.count

/-- This test uses the complete coefficient list, so no auxiliary choice
of returned lists needs to be made in the surrounding argument. -/
def RayInput (T : Table Ground) (m : Posn Ground) (u r v : ℕ) :=
  ∀ (p : Paint) (x y z : ↥(points u)), x.val.1 ≠ y.val.1 → x.val.1 ≠ z.val.1 →
  TwoRayHyp T x y z m (p.val.symm 1) (p.val.symm 2) (p.val.symm 3)
    (repeats r) (fun _ => points v) (tolerance r)

def one (T : Table Ground) (m : Posn Ground) (u v : ℕ) (q : Index u) (i : T.Active) :=
  trial m v q.1 q.2.1 q.2.2.1 q.2.2.2 (T.colors i)

theorem per_triangle (core : Core T) (a : Third.Rates u r t) (hm : small omegaK u m)
    (room : 4*r+repeats r+22 ≤ v) (paid : v ≤ actionDepth) (rays : RayInput T m u r v)
    (q : Index u) : mass T.wt (one T m u v q) ≤ (r:ℝ)⁻¹ := by
  obtain ⟨p,x,y,z⟩ := q
  by_cases h : x.val.1 ≠ y.val.1 ∧ x.val.1 ≠ z.val.1
  · have l (s : ↥(points u)) : Bdd omegaK r s.val :=
      ((mem_points _).mp s.property).mono a.ur
    have smallList := MoveVertex.candidates_depth (l x) (l y) (l z)
      (P := fun _ => points v) (N := repeats r) (b := v) (by omega)
      (fun _ _ _ hz => (mem_points _).mp hz)
    have pos : 0 < r := (by decide : 0 < 2048).trans_le a.r2048
    have up := MoveVertex.second_point T core.tests core.expand (l x) (l y) (l z)
      (hm.mono a.ur) (room.trans paid) pos (named p) h.1 h.2 (rays p x y z h.1 h.2)
    refine le_trans (mass_mono T.wt_nn ?_) up.le
    intro i hi
    exact ⟨hi.2.2.1,hi.2.2.2.mono (fun s hs => (mem_points _).mpr (smallList s hs))⟩
  have no (i : T.Active) : ¬ one T m u v (p,x,y,z) i := fun e => h ⟨e.1,e.2.1⟩
  simp only [mass,flag_false (no _),mul_zero,Finset.sum_const_zero]
  positivity

theorem doubles (core : Core T) (a : Third.Rates u r t) (hm : small omegaK u m)
    (room : 4*r+repeats r+22 ≤ v) (paid : v ≤ actionDepth) (rays : RayInput T m u r v) :
    mass T.wt (fun i => Weak (plane u) (T.colors i ∘ m) ∧
      ¬ Doubles (plane v) (T.colors i ∘ m)) ≤ (u:ℝ)⁻¹ := by
  have uv := a.ur.trans (show r ≤ v by omega)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le T.wt T.wt_nn (one T m u v)).trans ?_)
  · rintro i ⟨w,miss⟩
    obtain ⟨p,x,y,z,q⟩ := select uv w miss
    exact ⟨(p,x,y,z),q⟩
  refine (Finset.sum_le_sum (fun q _ => per_triangle core a hm room paid rays q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact charge a

theorem finish (core : Core T) (a : Third.Rates u r t) (hm : small omegaK u m)
    (room : 4*r+repeats r+22 ≤ v) (later : jump 7 v ≤ d) (paid : d ≤ actionDepth)
    (rays : RayInput T m u r v) :
    mass T.wt (fun i => Weak (plane u) (T.colors i ∘ m) ∧
      ¬ Cert (plane d) (T.colors i ∘ m)) ≤ localLoss := by
  have uv := a.ur.trans (show r ≤ v by omega)
  have vp := ((jump 7).grows v).trans (later.trans paid)
  have b := doubles core a hm room vp rays
  have c := Third.complete core (a.large.trans uv) later paid (hm.mono uv)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn b c).trans ?_)
  · rintro i ⟨w,n⟩
    by_cases e : Doubles (plane v) (T.colors i ∘ m)
    · exact .inr ⟨w.mono (plane_mono uv),e,n⟩
    exact .inl ⟨w,e⟩
  have b1 : (2:ℝ)^42 ≤ u := by
    exact_mod_cast ((by decide +kernel : 2^42 ≤ 2^816).trans (primeP_large.le.trans a.large))
  have b2 : (2:ℝ)^42 ≤ v := b1.trans (Nat.cast_le.mpr uv)
  have pos : (0:ℝ) < 2^42 := by norm_num
  exact (add_le_add (inv_anti₀ pos b1) (inv_anti₀ pos b2)).trans (by norm_num [localLoss])

#print axioms per_triangle
#print axioms doubles
#print axioms finish
end ConcreteF.Windows.Two

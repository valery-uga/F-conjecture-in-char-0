import ThirdRates

/-!
# The exact list and count for the two-center calculation

The coefficients of every candidate center and spoke are taken from
the initial short list. The normalization controls the pullback of
the larger list to the chart. We only count failures of the third
representative after two representatives have already been found.
-/
open scoped Classical BigOperators
open ExplicitCurve (P E)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
noncomputable section
namespace ConcreteF.Windows.Third
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {u r t : ℕ} {T : Table Ground} {o g : RatFunc Ground} {B : Finset (RatFunc Ground)}

def enlarged (o g : RatFunc Ground) (t : ℕ) := Row.allInFrame omegaK (E (Row.maxCost t)) o g

theorem inside_frame (a : Rates u r t) (hs : B ⊆ opSet omegaK (u+u+6))
    (pl : ∀ v ∈ B, v ∈ sectionPlane o g) : B ⊆ enlarged o g t :=
  fun v hv => Finset.mem_filter.mpr ⟨opSet_mono _
    (a.short.trans ((max_ge _).trans (E.grows _))) (hs hv),pl v hv⟩

theorem long_frame (o g : RatFunc Ground) (t : ℕ) :
    ∀ v ∈ enlarged o g t, v ∈ sectionPlane o g :=
  fun _ hv => (Finset.mem_filter.mp hv).2

def failure (T : Table Ground) (B C : Finset (RatFunc Ground)) (s : Index B) (i : T.Active) :=
  Weak B (T.colors i) ∧
    Thin C (T.colors i) s.1 s.2.1.val s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.val

theorem on_spokes {x x' y z : RatFunc Ground} {χ : RatFunc Ground → Fin 4} {p : Paint}
    (px : x ∈ sectionPlane o g) (py : y ∈ sectionPlane o g) (pz : z ∈ sectionPlane o g)
    (h : Thin (enlarged o g t) χ p x x' y z)
    (q : RatFunc Ground) (mq : q ∈ opSet omegaK (E (Row.maxCost t)))
    (ray : q ∈ onRays x {y-x,z-x}) (color : p.val (χ q) = 1) : q = x := by
  obtain ⟨v,hv,rq⟩ := ray
  rcases Finset.mem_insert.mp hv with rfl|e
  · exact h.lone q (Finset.mem_filter.mpr ⟨mq,includes_run px py rq⟩) (.inl rq) color
  rw [Finset.mem_singleton.mp e] at rq
  exact h.lone q (Finset.mem_filter.mpr ⟨mq,includes_run px pz rq⟩) (.inr rq) color

theorem main_test (a : Rates u r t) (room : jump 7 u ≤ actionDepth) (core : Core T)
    (go : g ∈ opSet omegaK u) (oo : o ∈ opSet omegaK u) (ng : g ≠ 0)
    (hs : B ⊆ opSet omegaK (u+u+6)) (pl : ∀ v ∈ B, v ∈ sectionPlane o g)
    (x x' : ↥B) (ne : x.val ≠ x'.val) :
    TranslationExclusion T (fun i => Weak B (T.colors i))
      (Row.tests omegaK t (x'.val-x.val)) (((r:ℝ)^12)⁻¹) (Row.precisionAt t) := by
  have sh : x'.val - x.val ∈ opSet omegaK t :=
    opSet_mono _ (a.old.trans a.row) (opSet_sub (hs x'.property) (hs x.property))
  exact Row.weak_exclusion T a.parameter (a.u100.trans a.first) a.precision_inv ng
    (sub_ne_zero.mpr ne.symm) (frame_direction (pl _ x.property) (pl _ x'.property))
    (opSet_mono _ a.first go) (opSet_mono _ a.first oo) sh
    (hs.trans (opSet_mono _ a.short)) pl core.tests core.expand
    ((E.grows _).trans (a.bound.trans room)) _ (fun _ h => h)

theorem on_frame (a : Rates u r t) (ng : g ≠ 0)
    (hs : B ⊆ opSet omegaK (u+u+6)) (pl : ∀ v ∈ B, v ∈ sectionPlane o g)
    (card : B.card ≤ P u)
    (each : ∀ s : Index B, mass T.wt (failure T B (enlarged o g t) s) ≤ (r:ℝ)⁻¹) :
    mass T.wt (fun i => Weak B (T.colors i) ∧ Doubles B (T.colors i) ∧
      ¬ Cert (enlarged o g t) (T.colors i)) ≤ (u:ℝ)⁻¹ := by
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le T.wt T.wt_nn
    (failure T B (enlarged o g t))).trans ?_)
  · rintro i ⟨w,d,bad⟩
    obtain ⟨p,x,x',y,z,h⟩ :=
      thin_of_incomplete ng (long_frame o g t) (inside_frame a hs pl) w d bad
    exact ⟨(p,x,x',y,z),w,h⟩
  refine (Finset.sum_le_sum (fun s _ => each s)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact a.total card

def missing (T : Table Ground) (m : Posn Ground) (u v : ℕ) (i : T.Active) :=
  Weak (plane u) (T.colors i ∘ m) ∧ Doubles (plane u) (T.colors i ∘ m) ∧
    ¬ Cert (plane v) (T.colors i ∘ m)

theorem image_count (hu : 100 ≤ u) (m : Posn Ground) : ((plane u).image m).card ≤ P u := by
  apply Finset.card_image_le.trans
  have h1 := Nat.mul_le_mul_right u hu
  rw [← sq] at h1
  have he := (show 2+2*(u+2) ≤ u^2 by omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 20))
  exact (Finset.card_le_card (plane_depth u)).trans
    ((opSet_card omegaK (u+2)).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (he.trans Nat.lt_two_pow_self.le))))

theorem in_chart (a : Rates u r t) {m : Posn Ground} (hm : small omegaK u m)
    (eq : ∀ q, m q ∈ sectionPlane o g ↔ isSection q)
    (bound : mass T.wt (fun i => Weak ((plane u).image m) (T.colors i) ∧
      Doubles ((plane u).image m) (T.colors i) ∧
      ¬ Cert (enlarged o g t) (T.colors i)) ≤ (u:ℝ)⁻¹) :
    mass T.wt (missing T m u (jump 7 u)) ≤ (u:ℝ)⁻¹ := by
  refine le_trans (mass_mono T.wt_nn ?_) bound
  rintro i ⟨w,d,no⟩
  exact ⟨w.push hm,d.push,fun c =>
    no ((c.pull hm (inverse_depth hm eq)).mono (plane_mono a.back))⟩

#print axioms on_spokes
#print axioms main_test
#print axioms on_frame
#print axioms in_chart
end ConcreteF.Windows.Third

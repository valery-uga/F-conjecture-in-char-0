import VecTreeOrbit

/-!
# The common stopping node and the projection estimates

One uses only finitely many minima. No minimizer is used to generate a
request. The output at the selected node contains each translate of its
first support by a requested multiplier.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {G I J N : Type*} [Group G] [Fintype I]
    {T : Table k} {D : I → G →* Posn k} {w : I → ℝ} {f : Vectors T I}

/-- The child averages and the common reference point in the larger hull. -/
structure Minima (T : Table k) (D : I → G →* Posn k)
    (w : I → ℝ) (f : Vectors T I) (o : Offer G J) (t : ℝ) where
  p : ↥o.center → ℝ
  q : ∀ j, ↥(o.lists j) → ℝ
  r : ↥o.output → ℝ
  first : minimumOn T D w f o.center p
  child : ∀ j, minimumOn T D w f (o.lists j) (q j)
  whole : minimumOn T D w f o.output r
  first_le : familySq T w (average T D p Subtype.val f) ≤
    familySq T w (average T D r Subtype.val f) + t^2
  child_le : ∀ j, familySq T w (average T D (q j) Subtype.val f) ≤
    familySq T w (average T D r Subtype.val f) + t^2

theorem minimumOn.min_le {S : Finset G} {p : ↥S → ℝ}
    (minim : minimumOn T D w f S p) (hw : ∀ i, 0 ≤ w i) (one : 1 ∈ S) :
    familySq T w (average T D p Subtype.val f) ≤ familySq T w f := by
  have b := minim.identity one
  exact sub_nonneg.mp (le_trans (wgt_nn hw fun i => sqNorm_nn T _) b)

theorem pick (hw : ∀ i, 0 ≤ w i) (size : familySq T w f ≤ 1)
    (find : ∀ S : Finset G, 1 ∈ S → ∃ p, minimumOn T D w f S p)
    {t : ℝ} (ht : 0 < t) (o : N → Offer G J)
    {L : Finset G} (h : Reaches o (levels t) L) :
    ∃ i, Nonempty (Minima T D w f (o i) t) := by
  let m (S : Finset G) :=
    if hS : 1 ∈ S then familySq T w (average T D (find S hS).choose Subtype.val f) else 0
  have attain (S : Finset G) (hS : 1 ∈ S) :
      ∃ p, minimumOn T D w f S p ∧
        m S = familySq T w (average T D p Subtype.val f) :=
    ⟨_, (find S hS).choose_spec, dif_pos hS⟩
  have good (S : Finset G) (hS : 1 ∈ S) : 0 ≤ m S ∧ m S ≤ 1 := by
    obtain ⟨p,hp,eq⟩ := attain S hS
    rw [eq]
    exact ⟨wgt_nn hw fun _ => sqNorm_nn T _, (hp.min_le hw hS).trans size⟩
  obtain ⟨i,low,rest⟩ := select o m t (fun S u => (good S u).1) (fun S u => (good S u).2)
    h (levels_spec ht)
  obtain ⟨p,hp,ep⟩ := attain _ (o i).hasOne
  obtain ⟨r,hr,er⟩ := attain _ (o i).output_one
  choose q hq eq using fun j => attain _ ((o i).listOne j)
  refine ⟨i,⟨⟨p,q,r,hp,hq,hr,?_,?_⟩⟩⟩
  · rwa [ep,er] at low
  intro j
  have u := rest j
  rwa [eq j,er] at u

namespace Minima
variable {o : Offer G J} {t : ℝ} (m : Minima T D w f o t)

def b := average T D m.p Subtype.val f
def z := average T D m.r Subtype.val f
def childAvg (j : J) := average T D (m.q j) Subtype.val f

theorem b_finite (hf : ∀ i, FiniteVec T (f i)) : ∀ i, FiniteVec T (m.b i) :=
  average_finite T D hf m.p Subtype.val

theorem z_finite (hf : ∀ i, FiniteVec T (f i)) : ∀ i, FiniteVec T (m.z i) :=
  average_finite T D hf m.r Subtype.val

theorem child_finite (hf : ∀ i, FiniteVec T (f i)) (j : J) :
    ∀ i, FiniteVec T (m.childAvg j i) := average_finite T D hf (m.q j) Subtype.val

theorem first_sq (x : G) (hx : x ∈ o.tests) :
    familySq T w (move T D x m.b - m.z) ≤ t^2 := by
  have proj := m.whole.compare m.first.1 (fun a => x * a.val)
    (fun a => o.pair_mem hx a.property)
  rw [← average_translate,move_sq] at proj
  exact proj.trans (sub_le_iff_le_add'.mpr m.first_le)

theorem center_sq : familySq T w (m.b-m.z) ≤ t^2 := by
  simpa only [move_one] using m.first_sq 1 o.test_one

theorem other_sq (j : J) : familySq T w (m.childAvg j - m.z) ≤ t^2 := by
  have proj := m.whole.compare (m.child j).1 Subtype.val (fun a => o.child_mem j a.property)
  exact proj.trans (sub_le_iff_le_add'.mpr (m.child_le j))

end Minima
#print axioms pick
#print axioms Minima.first_sq
#print axioms Minima.other_sq
end ConcreteF.TriEnergy.Tree

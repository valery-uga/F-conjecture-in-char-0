import ConfineEnergyMove

/-!
# The named-pair lower bound of Note S, §2

The two exclusions are used only on actual inverse images of members
of the transverse lists. The row law is arbitrary, with largest atom
at most 1/64. All norms use the full position group of the table.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Confine

variable {k A : Type*} [Field k] [Fintype A] {q : A → ℝ} (T : Table k)
    {x y z o l : RatFunc k} {w : k} {e d : ℕ} {p : Paint} {W : T.Active → Prop}

set_option maxHeartbeats 750000 in
theorem weighted (test : T.tests w d) (expanded : (T.expand w d).card ≤ 2*T.core.card)
    (hl : l ≠ 0) (px : x ∈ sectionPlane o l) (py : y ∈ sectionPlane o l)
    (pz : z ∈ sectionPlane o l)
    (hx : x ∈ opSet w e) (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64)
    (r : A → k) (inj : Function.Injective r) (hr : ∀ i, RatFunc.C (r i) ∈ opSet w e)
    (lim : e+4 ≤ d) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (sub : ∀ i, W i → named T w e p x y z i) (hw : α ≤ mass T.wt W) :
    2*(α^3/2^15) ≤ energy T q r y (indicator T W) + energy T q r z (indicator T W) := by
  let U := T.expand w d
  let B := fun i => base y z (r i)
  let F := fun i j => tip x y z (r i) (r j)
  let χ := fun i : T.Rows U => p.val ∘ T.χ U i
  let P := fun i a => χ i (B a) = 2
  let Q := fun i a => χ i (B a) = 3
  let V := fun a b => vec T y z (r a) (r b) (indicator T W)
  let Z := fun i : T.Rows U => fun a b => V a b (row T U i)
  have dis (i a) (t : P i a) (f : Q i a) : False :=
    (by decide : (2 : Fin 4) ≠ 3) (t.symm.trans f)
  have cap (i a b) : Z i a b ≤ flag (Q i b) := by
    by_cases pos : 0 < Z i a b
    · have good := (data T sub (hr a) (hr b) (row T U i) pos).2.1
      rw [flag_true (show Q i b from good)]
      dsimp only [Z,V,vec]
      split
      · exact zero_le_one
      exact flag_le _
    exact (not_lt.mp pos).trans (flag_nn _)
  have bm (a) : B a ∈ opSet w d := opSet_mono w (by omega) (base_mem hy hz (hr a))
  have fm (a b) : F a b ∈ opSet w d := opSet_mono w lim (tip_mem hx hy hz (hr a) (hr b))
  have bp (a) : B a ∈ sectionPlane o l := base_plane py pz _
  have fp (a b) : F a b ∈ sectionPlane o l := tip_plane px py pz _ _
  have br (a b) : runs (B a) (z-y) (B b) := base_runs y z _ _
  have leftB : TrialBound (T.W U) P Q Z := by
    refine trial_geometry T test expanded p leftPaint (by decide) (by decide) (by decide)
      hl (z-y) (x-y) B F bm fm bp fp br (fun a b => ⟨r b-r a,rfl⟩) Z ?_
    rintro i a ⟨b,hb⟩
    obtain ⟨t,_,c,f⟩ := data T sub (hr a) (hr b) (row T U i) hb
    exact ⟨t,⟨b,c⟩,fun j => (f _ (hr j)).1⟩
  have rightB : TrialBound (T.W U) Q P (fun i => Function.swap (Z i)) := by
    refine trial_geometry T test expanded p rightPaint (by decide) (by decide) (by decide)
      hl (z-y) (x-z) B (Function.swap F) bm (fun a b => fm b a) bp (fun a b => fp b a)
      br (fun a b => ⟨r a-r b,tip_right x y z _ _⟩) _ ?_
    rintro i b ⟨a,hb⟩
    obtain ⟨_,t,c,f⟩ := data T sub (hr a) (hr b) (row T U i) hb
    exact ⟨t,⟨a,c⟩,fun j => (f _ (hr j)).2⟩
  have obtained := lower (T.W U) (T.W_nn U) pq P Q Z ha ha1 dis cap leftB rightB
    ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 63/64)).trans
      (total T pq atom hy hz r inj hr lim W))
  have supp (a b) : ∀ i : T.Point, i.1 ∉ U → V a b i = 0 :=
    support T hy hz (hr a) (hr b) lim W
  obtain ⟨s,t⟩ := energies T q r y z (indicator T W)
  rw [← s,← t,← axis2_weight T q U V supp,
    ← axis2_weight T q U (fun j i => V i j) (fun j i => supp i j)]
  exact obtained

#print axioms weighted
end ConcreteF.Confine

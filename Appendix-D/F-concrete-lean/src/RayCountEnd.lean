import RayCountEnergy
import RayInitialThird

/-!
# Final two-ray comparison with a generic per-direction error estimate

Take W on positive rows. Zero-weight rows can be deleted at no cost.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayInitial
open ConcreteF.RayLaw (Law)
noncomputable section
namespace ConcreteF.RayCount
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {V A : Finset Ground} {e a b : ℕ} {q δ κ η : ℝ}
  (T : Table Ground) (H Q : Law Ground) (p : Paint)

abbrev richRow (A : Finset Ground) (a : ℕ) (η : ℝ) (c : Fin 4) :=
   richAt T H p (rich A Q η) a c

theorem different (test : T.tests omegaK a)
    (amp : ∀ x ∈ A, RatFunc.C x ∈ opSet omegaK e) (room : e+2 ≤ a)
    (j : Rows T a H) (pos : 0 < T.weights j.1.2)
    (z : read T a H p j 0 = 1)
    {u : Ground} (hu : RatFunc.C u ∈ opSet omegaK e)
    (c : richRow T H Q p A a η 2 j u) (d : richRow T H Q p A a η 3 j u) :
    False := by
  have law := Stars.paint_law (test j.1.1.val j.1.1.property) p
  have line : LinesOn (opSet omegaK a) (read T a H p j) := law.lines T.nn _ pos
  obtain ⟨s,hs,x⟩ := c.1
  obtain ⟨t,ht,y⟩ := d.1
  apply line 0 (RatFunc.X-RatFunc.C u) 0 s t
  · simpa using opSet_zero omegaK a
  · simpa only [zero_add,ray] using opSet_mono _ room (RayInitial.ray_mem hu (amp _ hs))
  · simpa only [zero_add,ray] using opSet_mono _ room (RayInitial.ray_mem hu (amp _ ht))
  · simpa using z
  · simpa only [zero_add,ray] using x
  · simpa only [zero_add,ray] using y

def restricted {J : Type*} (w : J → ℝ) (W : J → Prop) (j : J) : Prop :=
  W j ∧ 0 < w j

theorem restricted_mass {J : Type*} [Fintype J] {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (W : J → Prop) :
    mass w (restricted w W) = mass w W := by
  apply Finset.sum_congr rfl
  intro j _
  rcases (hw j).eq_or_lt with e|e
  · simp only [← e,zero_mul]
  · simp only [restricted,e,and_true]

theorem finish (test : T.tests omegaK b)
    (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (early : T.tests omegaK a)
    (size' : (T.expand omegaK a).card ≤ 2*T.core.card)
    (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e)
    (amp : ∀ x ∈ A, RatFunc.C x ∈ opSet omegaK e)
    (aroom : e+2 ≤ a) (room : e+2+a+4 ≤ b)
    (W : Rows T a H → Prop)
    (enter : ∀ j, W j → 0 < T.weights j.1.2 ∧
       Euv A 0 1 (read T a H p j) ∧ clearOn (indices V) A (read T a H p j) ∧
       richRow T H Q p A a η 2 j 0 ∧ richRow T H Q p A a η 3 j 1)
    {M : ℕ} (hN : 2 ≤ V.card) (hq : 0 ≤ q) (d : 0 ≤ δ) (hp : 0 ≤ κ)
    (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q)
    (gap : 2*δ+4*κ < q/(8*(M:ℝ)))
    (lo : q/2 ≤ mass (weight T a H) W)
    {ec ed : Rows T a H → Ground → Prop}
    (fc : Few true V ec W κ) (fd : Few false V ed W κ)
    (badC : ∀ t ∈ indices V, t ≠ 1 →
       mass (weight T a H) (fun j => Euv A t 1 (read T a H p j) ∧
        richRow T H Q p A a η 2 j t ∧ ¬ ec j ((-1)/(t-1))) ≤ δ)
    (badD : ∀ t ∈ indices V, t ≠ 0 →
       mass (weight T a H) (fun j => Euv A 0 t (read T a H p j) ∧
        richRow T H Q p A a η 3 j t ∧ ¬ ed j ((-1)/(t-0))) ≤ δ) :
    False := by
  have z : RatFunc.C (0:Ground) ∈ opSet omegaK e := by rw [map_zero]; exact opSet_zero _ _
  have o : RatFunc.C (1:Ground) ∈ opSet omegaK e := by rw [map_one]; exact opSet_one _ _
  have inc (j) (hj : W j) := (enter j hj).2.1
  have nd := weight_nn T a H
  have high := (mass_mono nd inc).trans (joint_upper T p H early size' z o amp aroom)
  refine table_contradiction T H p (rich A Q η) test size dirs amp room
    (fun _ _ _ h => h.1) W (fun j hj => ⟨(inc j hj).1,(enter j hj).2.2⟩)
    hN hq d hp mp mb gap lo high ⟨fc,?_,?_⟩ ⟨fd,?_,?_⟩
  · intro j hj t r ne
    change t = 1 at ne
    subst t
    exact different T H Q p early amp aroom j (enter j hj).1 (inc j hj).1
      o r (enter j hj).2.2.2.2
  · intro u v l _ t c ne
    have n : t ≠ 1 := ne
    have mem : t ∈ indices V := idx_mem v u l
    refine le_trans ?_ (badC t mem n)
    apply mass_mono nd
    rintro j ⟨hj,rj,bad⟩
    have e0 := inc j hj
    refine ⟨⟨e0.1,?_,rj.1,e0.2.2.2⟩,rj,bad⟩
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl
    · exact (enter j hj).2.2.1 _ mem
    · exact e0.2.1 _ (by simp)
  · intro j hj t r ne
    change t = 0 at ne
    subst t
    exact different T H Q p early amp aroom j (enter j hj).1 (inc j hj).1
      z (enter j hj).2.2.2.1 r
  · intro u v l _ t c ne
    have n : t ≠ 0 := ne
    have mem : t ∈ indices V := idx_mem u v l
    refine le_trans ?_ (badD t mem n)
    apply mass_mono nd
    rintro j ⟨hj,rj,bad⟩
    have e0 := inc j hj
    refine ⟨⟨e0.1,?_,e0.2.2.1,rj.1⟩,rj,bad⟩
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl
    · exact e0.2.1 _ (by simp)
    · exact (enter j hj).2.2.1 _ mem

theorem dyadic (s : ℕ) :
    let q : ℝ := ((4:ℝ)^s)⁻¹
    let M : ℕ := 256*4^s
    0 < M ∧ 128 ≤ (M:ℝ)*q ∧
      2*(q/256)^10+4*(q^2/2^24) < q/(8*(M:ℝ)) := by
  intro q M
  have pp : 0 < q := by dsimp [q]; positivity
  have one : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have eq : (M:ℝ)*q = 256 := by
    unfold M q
    push_cast
    field_simp
  exact ⟨by dsimp [M]; positivity, margins pp one eq⟩

#print axioms different
#print axioms finish
#print axioms dyadic
end ConcreteF.RayCount

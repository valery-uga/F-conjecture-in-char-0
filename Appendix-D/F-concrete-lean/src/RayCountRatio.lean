import RayCountTransport

/-!
# Signs of the reciprocal parameters in the third-ray count

The two applications use the sets V−u and u−V, respectively. At a
fixed ordered pair, only the directions reached from the third member
of the finite sample require an exceptional-set estimate.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.RayCount

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]

def shift (rev : Bool) (u v : k) := if rev then u-v else v-u

theorem inject_shift (rev : Bool) (u : k) : Function.Injective (shift rev u) := by
  intro x y h
  cases rev <;> simp [shift] at h <;> exact h

def diffs (rev : Bool) (V : Finset k) (u : k) := V.image (shift rev u)

def allowed (rev : Bool) (V : Finset k) (eligible : J → k → Prop)
    (u v l : ↥V) (j : J) :=
  u ≠ l ∧ eligible j (-(shift rev u.val v.val)/(l.val-u.val))

/-- The two instances of (7) that enter the count. -/
def Few (rev : Bool) (V : Finset k) (eligible : J → k → Prop)
    (W : J → Prop) (κ : ℝ) :=
  ∀ j, W j → ∀ u ∈ V, ∀ l ∈ V, u ≠ l →
    (((diffs rev V u).filter fun s => eligible j (-s/(l-u))).card : ℝ) ≤ κ * V.card

omit [Fintype J] in
theorem few_bound {rev : Bool} {V : Finset k} {eligible : J → k → Prop}
    {W : J → Prop} {κ : ℝ} (nonneg : 0 ≤ κ) (few : Few rev V eligible W κ)
    (u l : ↥V) (j : J) (hj : W j) :
    ((Finset.univ.filter fun v => u ≠ v ∧ allowed rev V eligible u v l j).card : ℝ)
           ≤ κ * Fintype.card ↥V := by
  rw [Fintype.card_coe]
  by_cases h : u = l
  · have empty : (Finset.univ.filter fun v => u ≠ v ∧ allowed rev V eligible u v l j) = ∅ := by
      ext v
      simp [allowed,h]
    rw [empty,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg nonneg (Nat.cast_nonneg _)
  refine le_trans ?_ (few j hj _ u.property _ l.property (fun e => h (Subtype.ext e)))
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (fun v : ↥V => shift rev u.val v.val) ?_ ?_
  · intro v hv
    obtain ⟨_,_,_,ok⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ v.property,ok⟩
  intro a _ b _ eq
  exact Subtype.ext (inject_shift rev _ eq)

def idx (u v l : k) := (l-u)/(v-u)

theorem straight (u v l : k) :
    (-1 : k)/idx u v l = -(shift false u v)/(l-u) := by
  simp [shift,idx,div_eq_mul_inv,mul_comm]
  ring

theorem reversed {u v : k} (ne : u ≠ v) (l : k) :
    (-1 : k)/(idx v u l-1) = -(shift true u v)/(l-u) := by
  have h : idx v u l - 1 = (l-u)/(u-v) := by
    unfold idx
    rw [div_sub_one (sub_ne_zero.mpr ne)]
    congr 1
    ring
  rw [h]
  simp [shift,div_eq_mul_inv,mul_comm]
  ring

/-- The source-side inputs for one of the two orientations. -/
structure Controlled (rev : Bool) (V : Finset k) (μ : J → ℝ) (W : J → Prop)
    (R : J → k → Prop) (eligible : J → k → Prop) (δ κ : ℝ) : Prop where
  few : Few rev V eligible W κ
  distinct : ∀ j, W j → ∀ d, R j d → d ≠ (if rev then 1 else 0)
  bad : ∀ u v l : ↥V, u ≠ v →
     let d := if rev then idx v.val u.val l.val else idx u.val v.val l.val
     let c : k := if rev then 1 else 0
     d ≠ c →
     mass μ (fun j => W j ∧ R j d ∧ ¬ eligible j ((-1)/(d-c))) ≤ δ

theorem diagonal {V : Finset k} {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    {W : J → Prop} {R eligible : J → k → Prop} {δ κ : ℝ}
    {rev : Bool} (hc : Controlled rev V μ W R eligible δ κ)
    (d0 : 0 ≤ δ)
    (u v l : ↥V) (ne : u ≠ v) :
    let d := if rev then idx v.val u.val l.val else idx u.val v.val l.val
    mass μ (fun j => W j ∧ R j d ∧ ¬ allowed rev V eligible u v l j) ≤ δ := by
  let d := if rev then idx v.val u.val l.val else idx u.val v.val l.val
  let c : k := if rev then 1 else 0
  intro
  by_cases eq : d = c
  · have vac : ∀ j, ¬(W j ∧ R j d ∧ ¬allowed rev V eligible u v l j) :=
      fun j h => hc.distinct j h.1 _ h.2.1 eq
    change mass μ (fun j => W j ∧ R j d ∧ ¬allowed rev V eligible u v l j) ≤ δ
    simpa only [mass,fun j => flag_false (vac j),mul_zero,Finset.sum_const_zero] using d0
  refine le_trans ?_ (hc.bad u v l ne eq)
  apply mass_mono hμ
  rintro j ⟨wj,rj,no⟩
  refine ⟨wj,rj,fun good => no ⟨?_,?_⟩⟩
  · intro ul
    apply eq
    have nv : u.val ≠ v.val := fun e => ne (Subtype.ext e)
    cases rev <;> simp [d,c,idx,← ul,sub_ne_zero.mpr nv]
  · have nv : u.val ≠ v.val := fun e => ne (Subtype.ext e)
    cases rev
    · simpa only [Bool.false_eq_true, ↓reduceIte,sub_zero,straight] using good
    · simpa only [↓reduceIte,reversed nv] using good

set_option maxHeartbeats 1300000 in
/-- The final comparison on the actual direction set. Inputs on the
source are the eligibility bound for each sign and the per-ray exceptions. -/
theorem compare {V : Finset k} [Nonempty ↥V] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j) (W : J → Prop)
    (C D : I → ↥V → Prop) (g : ↥V → ↥V → J ↪ I)
    (wt : ∀ u v, u ≠ v → ∀ j, w (g u v j) = μ j)
    {q δ κ : ℝ} {M : ℕ} (hN : 2 ≤ V.card)
    (hq : 0 ≤ q) (d : 0 ≤ δ) (hp : 0 ≤ κ)
    (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q)
    (gap : 2*δ+4*κ < q/(8*(M:ℝ)))
    (lo : q/2 ≤ mass μ W) (hi : mass μ W ≤ 2)
    (cover : ∀ u v j, u ≠ v → W j → C (g u v j) u ∧ D (g u v j) v)
    (hits : RayHits w C D)
    {rc rd ec ed : J → k → Prop}
    (ct : Controlled true V μ W rc ec δ κ)
    (dt : Controlled false V μ W rd ed δ κ)
    (transportC : ∀ u v l j, u ≠ v → W j →
        C (g u v j) l → rc j (idx u.val v.val l.val))
    (transportD : ∀ u v l j, u ≠ v → W j →
        D (g u v j) l → rd j (idx u.val v.val l.val)) : False := by
  refine push_contradiction hw hμ W C D g wt (by simpa using hN)
    hq d hp mp mb gap lo hi cover hits (allowed true V ec) (allowed false V ed)
    ?_ ?_ ?_ ?_
  · intro u v l ne
    refine le_trans ?_ (diagonal hμ ct d u v l ne)
    apply mass_mono hμ
    rintro j ⟨a,b,c⟩
    exact ⟨a,transportC v u l j ne.symm a b,c⟩
  · intro u v l ne
    refine le_trans ?_ (diagonal hμ dt d u v l ne)
    apply mass_mono hμ
    rintro j ⟨a,b,c⟩
    exact ⟨a,transportD u v l j ne a b,c⟩

  · intro u l j hj
    refine le_trans ?_ (few_bound hp ct.few u l j hj)
    apply le_of_eq
    apply congrArg (fun n : ℕ => (n : ℝ))
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]
  · intro u l j hj
    refine le_trans ?_ (few_bound hp dt.few u l j hj)
    apply le_of_eq
    apply congrArg (fun n : ℕ => (n : ℝ))
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter]

#print axioms compare
#print axioms few_bound
#print axioms diagonal
end ConcreteF.RayCount

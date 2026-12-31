import RayPatternBridge
import RayCountRatio

/-! Both orientations of the finite direction estimate. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
noncomputable section
namespace ConcreteF.RayPattern
variable {k J : Type*} [Field k] {w h c : k} {d n : ℕ}
    {E pairs : Finset (k×k)} {Y Z : Law k} {ε η κ : ℝ}
    {V I Xi : Finset k} {S : Finset (RatFunc k)}
    {χ : RatFunc k → Fin 4}

def start (rev : Bool) (V : Finset k) (u : k) := fun v : ↥V => RayCount.shift rev u v.val

theorem image_count (rev : Bool) (V : Finset k) (u : k) (p : k → Prop) :
    ((RayCount.diffs rev V u).filter p).card =
       (Finset.univ.filter (fun i => p (start rev V u i))).card := by
  have h : (RayCount.diffs rev V u).filter p =
      (Finset.univ.filter (fun i => p (start rev V u i))).image (start rev V u) := by
    ext x
    simp only [RayCount.diffs,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hp⟩
      exact ⟨⟨i,hi⟩,hp,rfl⟩
    · rintro ⟨i,hp,rfl⟩
      exact ⟨⟨i.val,i.property,rfl⟩,hp⟩
  rw [h, Finset.card_image_of_injective _
    (show Function.Injective (start rev V u) from
      fun _ _ e => Subtype.ext (RayCount.inject_shift rev u e))]

theorem direction_diffs [CharZero k] (rev : Bool) {u l : k}
    (hu : u ∈ V) (ne : u ≠ l)
    (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (tests : WordTests (start rev V u) E n (l-u) Y Xi κ ε)
    (en : 0 ≤ ε) (small : ε < η) (kp : 0 < κ)
    (dhj : DenseLine (Alpha E) n (κ*η)) :
    (((RayCount.diffs rev V u).filter fun s => Eligible χ h c Y Z η I (-s/(l-u))).card : ℝ) ≤
         κ * V.card := by
  let _ : Nonempty ↥V := ⟨⟨u,hu⟩⟩
  have b := direction_card _ T ray tests (sub_ne_zero.mpr ne.symm) en small kp dhj
  rw [Fintype.card_coe] at b
  rw [image_count]
  exact b.le

/-- A common sampling statement. The successful opposite pairs may depend
on the index j, but the law, the number of positions and the level's
finite direction sets do not. -/
theorem few [CharZero k] (rev : Bool) (col : J → RatFunc k → Fin 4)
    (scalar : J → k) (good : J → Prop)
    (en : 0 ≤ ε) (small : ε < η) (kp : 0 < κ)
    (cases : ∀ j, good j → ∃ E : Finset (k×k),
      TestsAt S (col j) w d (scalar j) c Z ε E I Xi ∧
      OneRay (col j) (scalar j) c Z η E ∧
      DenseLine (Alpha E) n (κ*η) ∧
      ∀ u ∈ V, ∀ l ∈ V, u ≠ l →
         WordTests (start rev V u) E n (l-u) Y Xi κ ε) :
    RayCount.Few rev V (fun j => Eligible (col j) (scalar j) c Y Z η I) good κ := by
  intro j hj u hu l hl ne
  obtain ⟨E,T,ray,dhj,words⟩ := cases j hj
  exact direction_diffs rev hu ne T ray (words u hu l hl ne) en small kp dhj

theorem letter_move {e : ℝ}
    (stable : ∀ t : k, Cheap w d t → ∀ f : k → ℝ, UnitBound f →
        |(𝔼 v ∈ V, f (t+v)) - (𝔼 v ∈ V, f v)| ≤ e)
    {a : k} (pos : Cheap w d a) (neg : Cheap w d (-a)) (rev : Bool) (u : k)
    (P : k → Prop) :
    prob (fun s => P (start rev V u s)) ≤ prob (fun s => P (start rev V u s + a)) + e := by
  let t := if rev then -a else a
  let f := fun v => flag (P (RayCount.shift rev u v))
  have ch : Cheap w d t := by unfold t; split <;> assumption
  have r := (abs_le.mp (stable t ch f (fun _ =>
    (abs_of_nonneg (flag_nn _)).trans_le (flag_le _)))).1
  have identity (v : k) : flag (P (RayCount.shift rev u v + a)) = f (t+v) := by
    refine congrArg flag (congrArg P ?_)
    cases rev <;> simp [RayCount.shift,t] <;> ring
  unfold prob start
  simp_rw [identity]
  change (𝔼 s : ↥V, f s.val) ≤ (𝔼 s : ↥V, f (t+s.val)) + e
  rw [subtype_avg V f,subtype_avg V (fun s => f (t+s))]
  linarith only [r]

theorem letter_cheap {e : k×k} (hx : Cheap w d e.1) (hy : Cheap w d e.2) :
    Cheap w (d+3) (inc e 1) := by
  unfold inc
  rw [one_mul]
  exact (hx.inv.sub hy.inv).inv

theorem wordTests_of_sampler {e : ℝ} (rev : Bool) (u : k) {d₀ : k}
    (en : 0 ≤ e) (small : n*e ≤ κ/2)
    (cheap : ∀ i ∈ E, Cheap w d i.1 ∧ Cheap w d i.2)
    (stable : ∀ t : k, Cheap w (d+4) t → ∀ f : k → ℝ, UnitBound f →
        |(𝔼 v ∈ V, f (t+v)) - (𝔼 v ∈ V, f v)| ≤ e)
    (moves : ∀ v : Letters E n, Trans Y ε (-(shift B v/d₀)))
    (xi : ∀ v : Letters E n, ∀ r ∈ Y.support, amp r d₀ v ≠ 0 → amp r d₀ v ∈ Xi) :
    WordTests (start rev V u) E n d₀ Y Xi κ ε := by
  refine wordTests_of_letters en small moves xi ?_
  intro pair hp P
  have low := letter_cheap (cheap _ hp).1 (cheap _ hp).2
  exact letter_move stable (low.rise (Nat.le_succ _)) low.neg rev u P

#print axioms direction_diffs
#print axioms few
#print axioms wordTests_of_sampler
end ConcreteF.RayPattern

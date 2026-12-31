import RayPatternForce
import RayMatrixDefs
import RayLaw

/-! From the one-ray hit set and the three D readings to the affine-law contradiction. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
noncomputable section
namespace ConcreteF.RayPattern
variable {k : Type*} [Field k]

def f (χ : RatFunc k → Fin 4) (h c x : k) : ℝ := flag (χ (point h c x) = 2)
def fd (χ : RatFunc k → Fin 4) (h c i x : k) : ℝ :=
  flag (χ (point h (c-1/i) x) = 3)
def hits (χ : RatFunc k → Fin 4) (h c i r : k) : Prop :=
  r ≠ 0 ∧ χ (step h c i r) = 3

def Eligible (χ : RatFunc k → Fin 4) (h c : k) (Y Z : Law k) (η : ℝ)
    (I : Finset k) (i : k) : Prop :=
  i ∈ I ∧ i ≠ 0 ∧ 3*η ≤ Y.avg (fun r => flag (hits χ h c i r)) ∧
    Z.avg (fd χ h c i) ≤ 1-3*η

def inc (e : k × k) (D : k) : k := D * (1/((1/e.1)-(1/e.2)))

structure OneRay (χ : RatFunc k → Fin 4) (h c : k) (Z : Law k)
    (η : ℝ) (E : Finset (k × k)) : Prop where
  legal : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 ≠ 0 ∧ e.1 ≠ e.2
  diff : ∀ e ∈ E, f χ h c e.1 ≠ f χ h c e.2
  covers : uncovered Z (f χ h c) E < η

/-- The inputs from the early level and the explicit tests in the late level. -/
structure TestsAt (S : Finset (RatFunc k)) (χ : RatFunc k → Fin 4)
    (w : k) (d : ℕ) (h c : k) (Z : Law k) (ε : ℝ) (E : Finset (k × k))
    (I Xi : Finset k) : Prop where
  exists_ops : opSet w (d+5) ⊆ S
  ex : ExcludesOn (opSet w d) χ
  lines : LinesOn S χ
  hn : h ≠ 0
  center : χ 0 = 1
  absence : ∀ e ∈ E, χ (point h c e.1) ≠ 1 ∧ χ (point h c e.2) ≠ 1
  absent : ∀ i ∈ I, i ≠ 0 → ∀ r ∈ Xi, ∀ r' ∈ Xi, r ≠ r' →
     ∀ z ∈ Z.support, z ≠ r'/(r'-r) → χ (target h c i r r' z) ≠ 1
  atoms : ∀ z, Z.p z ≤ ε
  affine : ∀ i ∈ I, i ≠ 0 → ∀ r ∈ Xi, ∀ r' ∈ Xi, r ≠ r' →
    Change Z ε (phi i r r')
  ready : ∀ i ∈ I, ∀ r ∈ Xi, ∀ r' ∈ Xi, ∀ e ∈ E, ∀ s ∈ Xi, ∀ z ∈ Z.support,
    Ready (opSet w d) h c i (inc e (r'-r)) (1/e.1) (1/e.2) r r' s z

structure Success (χ : RatFunc k → Fin 4) (h c : k) (I Xi : Finset k)
    (i r : k) : Prop where
  index : i ∈ I
  nonzero : i ≠ 0
  recip : r ∈ Xi
  good : hits χ h c i r

variable {χ : RatFunc k → Fin 4} {w h c i r r' z : k}
  {S : Finset (RatFunc k)} {d : ℕ} {Y Z : Law k}
  {η ε : ℝ} {E : Finset (k×k)} {I Xi : Finset k}

theorem inc_ne {e : k×k} (hx : e.1 ≠ e.2) {Δ : k} (hd : Δ ≠ 0) : inc e Δ ≠ 0 := by
  refine mul_ne_zero hd (one_div_ne_zero (sub_ne_zero.mpr ?_))
  simpa only [one_div, Ne,inv_inj] using hx

theorem inc_pair {e : k×k} (hx : e.1 ≠ e.2) (r r' : k) :
    r + inc e (r'-r)*(1/e.1) = r' + inc e (r'-r)*(1/e.2) := by
  have hz : (1/e.1)-(1/e.2) ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa only [one_div,Ne,inv_inj] using hx
  have g : inc e (r'-r)*((1/e.1)-(1/e.2)) = r'-r := by
    unfold inc
    field_simp
  linear_combination g

theorem success_force (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (first : Success χ h c I Xi i r) (second : Success χ h c I Xi i r') (ne : r ≠ r')
    (more : ∀ e ∈ E,
      Success χ h c I Xi (i+inc e (r'-r)) (r+inc e (r'-r)*(1/e.1)))
    (hz : z ∈ Z.support) (zn : z ≠ r'/(r'-r))
    (ok : ¬ misses (f χ h c) E z) :
    fd χ h c i (phi i r r' z) = 1 := by
  unfold misses at ok
  push Not at ok
  obtain ⟨e,he,hit⟩ := ok
  obtain ⟨nx,ny,nxy⟩ := ray.legal e he
  let a := inc e (r'-r)
  let s := r+a*(1/e.1)
  have third := more e he
  have data : Data h a (1/e.1) (1/e.2) r r' s :=
    ⟨T.hn,inc_ne nxy (sub_ne_zero.mpr ne.symm),one_div_ne_zero nx,one_div_ne_zero ny,
     first.good.1,second.good.1,third.good.1,ne,rfl,inc_pair nxy _ _⟩
  have bad := T.absence e he
  have hf : ¬(χ (point h c e.1) = 2 ↔ χ (point h c e.2) = 2) := by
    intro eq
    exact ray.diff e he (congrArg flag (propext eq))
  have zc : χ (point h c (interp e.1 e.2 z)) = 2 := by
    by_contra hh
    exact hit (flag_false hh)
  have force := data.force T.exists_ops T.ex T.lines
    (T.ready i first.index r first.recip r' second.recip e he s third.recip z hz)
    T.center
  simp only [one_div, inv_inv] at force
  have got := force bad.1 bad.2 hf first.good.2 second.good.2 third.good.2 zc zn
    (T.absent i first.index first.nonzero r first.recip r' second.recip ne z hz zn)
  apply flag_true
  rwa [target_to_point _ _ first.nonzero] at got

theorem no_success (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (en : 0 ≤ ε) (small : ε ≤ η)
    (eligible : Eligible χ h c Y Z η I i)
    (first : Success χ h c I Xi i r) (second : Success χ h c I Xi i r') (ne : r ≠ r')
    (more : ∀ e ∈ E,
      Success χ h c I Xi (i+inc e (r'-r)) (r+inc e (r'-r)*(1/e.1))) : False := by
  let m := misses (f χ h c) E
  let d' := fd χ h c i
  let e := r'/(r'-r)
  have ub : UnitBound d' := fun _ => (abs_of_nonneg (flag_nn _)).trans_le (flag_le _)
  have comp : 1 - Z.avg (fun z => flag (m z)) - Z.avg (fun z => flag (z=e)) ≤
      Z.avg (fun z => d' (phi i r r' z)) := by
    rw [← Z.avg_const 1,← Z.avg_sub,← Z.avg_sub]
    apply Z.avg_mono
    intro z hz
    by_cases hm : m z
    · rw [flag_true hm, sub_self]
      exact (sub_nonpos.mpr (flag_nn _)).trans (flag_nn _)
    by_cases eq : z = e
    · rw [flag_true eq, flag_false hm, sub_zero, sub_self]
      exact flag_nn _
    rw [flag_false hm,flag_false eq,sub_zero,sub_zero]
    exact (success_force T ray first second ne more hz eq hm).symm.le
  have affine := (abs_le.mp (T.affine i first.index first.nonzero r first.recip r'
    second.recip ne d' ub)).2
  have cover : Z.avg (fun z => flag (m z)) < η := ray.covers
  have neg : Z.avg d' ≤ 1-3*η := eligible.2.2.2
  have atom := Z.atom en T.atoms e
  linarith only [comp, affine, cover, neg, atom, small]

#print axioms success_force
#print axioms no_success
end ConcreteF.RayPattern

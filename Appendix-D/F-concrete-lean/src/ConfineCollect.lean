import ConfineFamily

/-!
# A single function covering all the possible second copies

The weights are uniform on the labelled choices, including choices
that never occur. Coefficients depend on the input list, independently
of all local precision offers and later tests.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 880000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {S : Signed.Places} {u n d A r : ℕ} {v η β : ℝ}
    {I : Type} [Fintype I] {o h : RatFunc Ground}
    {W : I → T.Active → Prop} {F : T.Active → Prop}
    {w : I → T.Point → ℝ}

def share (I : Type) [Fintype I] (_ : I) := (Fintype.card I:ℝ)⁻¹

theorem weight_law (I : Type) [Fintype I] [Nonempty I] : IsLaw (share I) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
  simp only [share,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

variable [Nonempty I]

theorem weight_unit (h : ∀ j, UnitVector T (w j)) : UnitVector T (mix T (share I) w) :=
  ⟨finiteVec_mix T _ (fun i => (h i).finite),mix_nn T (weight_law I) (fun i => (h i).nn),
    fun x => (weight_law I).le (fun i => (h i).upper x),
    (rootNorm_mix_le T (weight_law I) (fun i => (h i).finite)).trans
      ((weight_law I).le (fun i => (h i).norm))⟩

theorem weight_drift (a : ∀ j, UnitVector T (w j)) (p : Posn Ground)
    (b : ∀ j, rootNorm T (shift T p (w j)-w j) ≤ η) :
    rootNorm T (shift T p (mix T (share I) w) - mix T (share I) w) ≤ η := by
  rw [shift_mix,←mix_sub]
  exact (rootNorm_mix_le T (weight_law I) (fun i => ((a i).finite.shift p).sub
    (a i).finite)).trans ((weight_law I).le b)

theorem weight_joint (a : ∀ j, UnitVector T (w j))
    (b : ∀ j, Joint T (w j) S v u d η o h) :
    Joint T (mix T (share I) w) S v u d η o h := by
  intro x mx lx
  exact ⟨fun _ hm => weight_drift a _ (fun j => (b j x mx lx).1 _ hm),
    fun y my ly _ hm => weight_drift a _ (fun j => (b j x mx lx).2 y my ly _ hm)⟩

theorem weight_cover (a : ∀ j, UnitVector T (w j))
    (b : ∀ j, mass T.wt (fun i => W j i ∧ w j (row T T.core i) < finalLevel β) ≤ 6*β)
    (all : ∀ i, 0 < T.wt i → F i → ∃ j, W j i) :
    mass T.wt (fun i => F i ∧ mix T (share I) w (row T T.core i)
      < finalLevel β / Fintype.card I) ≤ (Fintype.card I:ℝ)*(6*β) := by
  let E := fun j i => W j i ∧ w j (row T T.core i) < finalLevel β
  refine le_trans (Pencil.mass_pos T.wt_nn ?_) ((mass_exists_le _ T.wt_nn E).trans ?_)
  · rintro i hi ⟨hit,low⟩
    obtain ⟨j,hj⟩ := all i hi hit
    have l (x : T.Point) : w j x / (Fintype.card I:ℝ) ≤ mix T (share I) w x := by
      rw [div_eq_mul_inv,mul_comm]
      exact Finset.single_le_sum (f:=fun k => share I k * w k x)
        (fun k _ => mul_nonneg ((weight_law I).nn k) ((a k).nn x)) (Finset.mem_univ j)
    exact ⟨j,hj,(div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < Fintype.card I)).mp
      ((l _).trans_lt low)⟩
  refine (Finset.sum_le_sum (fun j _ => b j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem collective (K : Size)
    (spec : ∀ i, (∃ j, W i j) → ∃ y z, Nonempty (Data T (W i) u n o h y z))
    (all : ∀ i, 0 < T.wt i → F i → ∃ j, W j i)
    (big : primeP ≤ u) (low : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (few : Fintype.card I ≤ count A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 8 K A ≤ n) (cap : n ≤ d) :
    ∃ r, A ≤ r ∧ K r ≤ H 8 K A ∧ ∃ g : T.Point → ℝ,
      UnitVector T g ∧ Joint T g (sites r) (r:ℝ)⁻¹ u (K r) η o h ∧
      mass T.wt (fun i => F i ∧ g (row T T.core i) < finalLevel β / Fintype.card I)
        ≤ (Fintype.card I:ℝ)*(6*β) := by
  obtain ⟨r,ar,kr,got⟩ := all_choices K spec big low hb ht he he1 few test ex lim cap
  choose w hv hj miss using got
  exact ⟨r,ar,kr,mix T (share I) w,weight_unit hv,weight_joint hv hj,weight_cover hv miss all⟩

#print axioms collective
end ConcreteF.Confine

import FixedPencil

/-!
# Covering both alternatives by a single prescribed row action

Use the 81 ordinary side slots, retaining only those equal to L.
Mix their uniform average with the witness from nonconcurrent triples.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Pencil
open ConcreteF.TriEnergy.Tree (pairWeight)
open ConcreteF.TriEnergy.Signed (Places)
open ConcreteF.JointWindow (UnitVector Near Valid)
open ConcreteF.SecondChart (Bdd)
noncomputable section
namespace ConcreteF.FixedPencil
set_option maxHeartbeats 900000
set_option maxRecDepth 4050

variable {T : Table Ground} {S : Places} {v α η : ℝ} {u d : ℕ}
variable {L : Pt Ground} {r : Nine} {f : Occ → T.Point → ℝ}

def direct (T : Table Ground) (L : Pt Ground) (r : Nine) (f : Occ → T.Point → ℝ)
    (τ : ℝ) (i : T.Active) :=
  ∃ j, edge r j = L ∧ τ ≤ f j (row T T.core i)

def accepts (T : Table Ground) (L : Pt Ground) (r : Nine) (f : Occ → T.Point → ℝ)
    (τ : ℝ) (i : T.Active) :=
  direct T L r f τ i ∨ ∃ j, holds T (edge r) f τ j i

theorem direct_mix (unit : ∀ j, UnitVector T (f j)) (eta : 0 < η)
    (near : ∀ j, Near T (f j) (rowOp (edge r j).2 (edge r j).1) S v d η)
    (L : Pt Ground) (τ : ℝ) :
    ∃ g : T.Point → ℝ, UnitVector T g ∧ Near T g (rowOp L.2 L.1) S v d η ∧
        ∀ i, direct T L r f τ i → τ/81 ≤ g (row T T.core i) := by
  let a := fun j => if edge r j = L then f j else 0
  have both (j) : UnitVector T (a j) ∧ Near T (a j) (rowOp L.2 L.1) S v d η := by
    dsimp only [a]
    split
    · rename_i e
      exact ⟨unit j,by rw [← e]; exact near j⟩
    refine ⟨unit_zero _,fun _ _ => ?_⟩
    rw [shift_zero,sub_zero,rootNorm_zero]
    exact eta.le
  have hv (j) := (both j).1
  refine ⟨mix T (Confine.share Occ) a,Confine.weight_unit hv,
    fun _ h => Confine.weight_drift hv _ (fun j => (both j).2 _ h),?_⟩
  rintro i ⟨j,e,lo⟩
  have card : Fintype.card Occ = 81 := by simp [Occ,Fintype.card_prod]
  have l := Finset.single_le_sum
    (f := fun k => Confine.share Occ k * a k (row T T.core i))
    (fun k _ => mul_nonneg ((Confine.weight_law Occ).nn k) ((hv k).nn _)) (Finset.mem_univ j)
  refine le_trans ?_ l
  rw [Confine.share,card,Nat.cast_ofNat,show a j = f j from if_pos e,mul_comm,←div_eq_mul_inv]
  gcongr

theorem narrower {β τ : ℝ} (vpos : 0 < v) :
    finalWidth d β τ η v ≤ v := by
  have first : 0 < middleWidth β τ η v := JointWindow.inner_pos vpos _
  have last : 0 < lastWidth β τ η v := JointWindow.inner_pos first _
  exact (TriEnergy.Pencil.shrink_le _ last.le).trans ((JointWindow.inner_le first _).trans
    (JointWindow.inner_le vpos _))

theorem merge_at (ri : Valid (charge α) (firstLevel α) η)
    (hs : S.Nonempty) (vp : 0 < v) (v1 : v ≤ 1) (big : primeP ≤ u+4)
    (room : u+4+5 ≤ d) (hr : ∀ i, Bdd omegaK u (r i)) (l : Bdd omegaK (u+4) L)
    (hv : ∀ j, UnitVector T (f j))
    (near : ∀ j, Near T (f j) (rowOp (edge r j).2 (edge r j).1)
      S v (pencilCost α η d) (drift α η)) :
    ∃ g : T.Point → ℝ, UnitVector T g ∧
      Near T g (rowOp L.2 L.1) S (finalWidth (u+4) (charge α) (firstLevel α) η v) d η ∧
      mass T.wt (fun i => accepts T L r f (firstLevel α) i ∧
        g (row T T.core i) < outcome α/2) ≤ M*(2*charge α) := by
  obtain ⟨w,unit,motion,cost⟩ := merge ri hs vp v1 big room (edge_bound hr) hv near
  obtain ⟨g,ug,dg,high⟩ := direct_mix hv (initial_pos ri) near L (firstLevel α)
  let F := ![w,g]
  have uu (j) : UnitVector T (F j) := by fin_cases j; exact unit; exact ug
  refine ⟨_,Confine.unit_pair uu,Confine.near_pair uu ?_,?_⟩
  · intro j
    fin_cases j
    · exact (motion L l).2
    exact dg.weaken (Finset.Subset.refl _) (narrower vp) (cost_ge _ _ _) (initial_le ri)
  refine (mass_mono T.wt_nn ?_).trans cost
  rintro i ⟨direct|triple,small⟩
  · have l : outcome α ≤ firstLevel α/81 := by
      have hh := (valid2 ri).smaller.trans ri.smaller
      exact div_le_div₀ ri.positive.le hh (by norm_num) (by norm_num [M])
    have low := (l.trans (high i direct))
    have h : outcome α/2 ≤ g (row T T.core i)/2 := by gcongr
    exact False.elim (small.not_ge (h.trans (Confine.half_point uu 1 _)))
  exact ⟨triple, (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp
    ((Confine.half_point uu 0 _).trans_lt small)⟩

#print axioms merge_at
end ConcreteF.FixedPencil

import ObserveBaseRow
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {B : ℕ} {h l : RatFunc Ground}
open Fluct (anchorMatrix)
variable {r σ : Ground} {X Y Z u : RatFunc Ground}

def margin (B : ℕ) := (E B:ℝ)⁻¹ * rowPrice B

theorem margin_small (big : primeP ≤ B) : 12*margin B ≤ (B:ℝ)⁻¹/2 := by
  have hi := Regular.p100 big
  have b := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have one := b.weaken (by omega : 1 ≤ B)
  have two := b.weaken (by omega : 2 ≤ B)
  have prod := (two.mul (scalarWithin big le_rfl)).add one
  have small : 24*(2*scalarBound B+1)*B ≤ E B :=
    (((b.weaken (by omega : 24 ≤ B)).mul prod).mul b).pay (by omega)
  have bp := primeP_prime.pos.trans_le big
  have ep := bp.trans_le (E.grows B)
  have h : 24*(E B:ℝ)⁻¹*rowPrice B ≤ (B:ℝ)⁻¹ := by
    rw [mul_right_comm,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    unfold rowPrice
    exact_mod_cast small
  unfold margin
  linarith only [h]

theorem row_close (big : primeP ≤ B) (ne : σ ≠ 0) (hr : r ≠ 0)
    (sr : C r ∈ opSet omegaK (lineDepth B))
    (nr : placeNorm v (r-1) ≤ (E B:ℝ)⁻¹)
    (xy : X-Y ∈ box linear v (lineDepth B) (rowPrice B))
    (tiny : u ∈ box linear v (lineDepth B) (E B:ℝ)⁻¹)
    (dir : Z+u-Y ∈ box linear v (lineDepth B) (rowPrice B)) :
    let q := (anchorMatrix X Y (Z+u) σ).row r
    let S := box linear v (lineDepth B+7) (11*margin B)
    q.1-Y ∈ S ∧ q.2.1-Z ∈ S ∧ q.2.2-X ∈ S := by
  have hi := primeP_prime.two_le.trans (big.trans (E.grows B))
  have lo : (E B:ℝ)⁻¹ ≤ 1/2 := by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi)
  obtain ⟨a,b,c⟩ := ratio_small _ nr lo
  obtain ⟨da,db,dc⟩ := ratio_depths sr
  have up := Nat.le_add_right (lineDepth B) 5
  have hi' := box_mono up le_rfl dir
  have nn : 0 ≤ margin B := by unfold margin rowPrice; positivity
  have one : (E B:ℝ)⁻¹ ≤ margin B := le_mul_of_one_le_right (by positivity)
    (by unfold rowPrice; simp)
  have A := box_scale hi' (opSet_mono _ (by omega) da) a
  have L := box_scale hi' (opSet_mono _ (by omega) db) b
  have G := box_scale hi' dc c
  have U := box_scale (box_mono up le_rfl xy)
    (t:=r-1) (by rw [map_sub,map_one]; exact opSet_mono _ (by omega) (opSet_sub sr (opSet_one _ _))) nr
  have t := box_mono (Nat.le_add_right (lineDepth B) 6) le_rfl tiny
  rw [row_eq X Y Z u ne hr]
  simp only [add_sub_cancel_left,add_assoc]
  refine ⟨box_mono (Nat.le_succ _) ?_ A,box_mono le_rfl ?_ (box_add t L),
    box_mono le_rfl ?_ (box_add U G)⟩ <;> unfold margin at * <;> linarith only [nn,one]

#print axioms row_close
end ConcreteF.Windows.Observe

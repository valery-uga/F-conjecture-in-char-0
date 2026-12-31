import GroupAffinePart

/-! Continuation version of TagMatchData. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Bdd Good sec)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b r j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {x y z : Pt Ground}
open ConcreteF.Windows.Observe
open RatFunc (X C)
variable {w n s : ℕ}
variable {d : ℕ} {f : ↥(sites s) → T.Point → ℝ}

theorem square_piece (big : primeP ≤ u) (low : jump 1010 u ≤ b)
    (early : jump 5 b ≤ w) (sd : s ≤ d) (plus : w ≤ d) (dr : d ≤ r)
    (dep : rise K (j+14) r ≤ n)
    (fam : Family T f (squareTests s d n 0) (2*loss w))
    (cov : mass T.wt (emptyAt T B f (squareOut u)) ≤ 11*loss u) :
    Nonempty (Piece T B u b r (singles (Row.motion (X^2)) (sites r) (rise K (j+14) r) r)) := by
  obtain ⟨fee,pr⟩ := rates4 big low early
  have hi := big.trans (((jump 1010).grows _).trans (low.trans (((jump 5).grows _).trans early)))
  have hd := hi.trans plus
  have nn := (pos hi).le
  have pos2 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) nn
  have rate : 2*loss w ≤ loss (budget3 b) := by linarith only [nn,fee]
  have sr := sd.trans dr
  have sq : placed T (X^2) s n d (2*loss w) f := by
    have eq : squareMove 0 = Row.motion ((X : RatFunc Ground)^2) := by simp [squareMove]
    unfold placed
    rw [←eq]
    exact Family.relax T fam pos2 le_rfl (fun _ => Finset.subset_union_right)
  have con : Family T f (singles moveConst (sites s) n d) (2*loss w) :=
    Family.relax T fam pos2 le_rfl (fun _ => Finset.subset_union_left)
  refine ⟨⟨_,pad_move sr hd dr dep pos2 rate sq,
    pad_constant sr hd dr ((piece_depth K j r).1.trans dep) pos2 (rate.trans pr) con,?_⟩⟩
  have level : loss (jump 210 u) ≤ squareOut u :=
    (WordEst.inv_mono (p100 (big.trans ((jump 125).grows u)))
      (jump_order (by decide : 125 ≤ 210) u)).trans (square_lower big).2.2.2.1
  exact (pad_cover sr (fun _ h => h) level cov).trans (by linarith only [pos big])

theorem base_piece (big : primeP ≤ u) (low : jump 1010 u ≤ b)
    (early : jump 5 b ≤ w) (sd : s ≤ d) (plus : w ≤ d) (dr : E d ≤ r)
    (dep : rise K (j+14) r + 2 ≤ n) (hy : Bdd omegaK d y)
    (fam : Family T f (centered s d n) (8*loss w))
    (cov : mass T.wt (emptyAt T B f (rowLevel u)) ≤ 7*loss u) :
    Nonempty (Piece T B u b r (fun i => axisSet (baseAt y) i.val (rise K (j+14) r) (loss r))) := by
  obtain ⟨fee,pr⟩ := rates4 big low early
  have hi := big.trans (((jump 1010).grows _).trans (low.trans (((jump 5).grows _).trans early)))
  have hd := hi.trans plus
  have nn := (pos hi).le
  have pos8 := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) nn
  have rate : 2*(8*loss w) ≤ loss (budget3 b) := by linarith only [fee]
  have wr := (E.grows _).trans dr
  have fam' := base_family hd sd dr (wr.trans ((rise K (j+14)).grows _)) dep hy fam
  have dd := (piece_depth K j r).1.trans ((Nat.le_add_right _ 2).trans dep)
  refine ⟨⟨_,raise_bound fam' (by positivity) rate,
    pad_constant (sd.trans wr) hd wr dd pos8
      ((show 8*loss w ≤ loss (budget3 b) by linarith only [nn,fee]).trans pr)
      (keep_constant pos8 fam),?_⟩⟩
  have level : loss (jump 210 u) ≤ rowLevel u :=
    WordEst.inv_mono (p100 (big.trans ((jump 6).grows u))) (jump_order (by decide) _)
  exact (pad_cover (sd.trans wr) (fun _ h => h) level cov).trans (by linarith only [pos big])

#print axioms base_piece
#print axioms square_piece
end ConcreteF.Windows.Regular

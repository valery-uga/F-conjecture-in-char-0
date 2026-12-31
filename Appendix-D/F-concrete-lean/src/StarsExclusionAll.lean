import StarsExclusionRows
import FluctuationH

/-!
# The exceptional row and the common contradiction

The regular case is covered by all three variance inequalities.
With a horizontal mixed row we instead apply the finite fluctuation
inequality at the very same selected profile scale. The proof requires
only finitely many shifts of bounded arithmetic depth.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row

variable {k H J Y : Type*} [Field k] [Fintype H] [Fintype J] [Fintype Y]
  {T : Table k} {U : Finset (Posn k)}
  {o v h : RatFunc k} {r : H → k} {p : Paint}
  {w : k} {s m d : ℕ} {f : T.Point → ℝ} {α : ℝ}
  {W : J → Witness H k} {S : Y → Spot H k}

theorem exceptional_exclusion [Nontrivial H] (input : Inputs w d s α o v h r W S)
    (test : T.tests w d) (hU : U ⊆ T.expand w d)
    (support : ∀ i, i.1 ∉ U → f i = 0) (norm : rootNorm T f ≤ 1)
    (drift : Drift T h f w (E s) (Sc.eps α (Fintype.card H)))
    (abund : ThickRows T U o v h r p W S α f)
    (h1 : covers W 1) (h2 : covers W 2)
    (hv : ∀ c : k, v ≠ RatFunc.C c * h) (many : 5 ≤ Fintype.card H)
    {i : H} {j : J} (ex : Exception W r i j) : False := by
  obtain ⟨m,sm,lim,q,hq,st,_,high⟩ :=
    high_rows input test hU support norm drift abund h1 h2
  let n := Fintype.card H
  let N := Sc.changes α n
  let ε := 5 * Sc.eps α n
  let D := scalars w m
  let μ := density T U f
  let χ := painting T U p
  let X := color T U o v h r p
  let G := fun b => High W (Sc.a α) (Sc.Θ α) (freq (profile Subtype.val X q) b)
  let g := otherRow r i
  let l : ↥(other i) := ⟨(W j).r, Finset.mem_erase.mpr ⟨ex.other,Finset.mem_univ _⟩⟩
  have mn := other_size i
  have nodes : 4 ≤ Fintype.card ↥(other i) := by have := other_card i; omega
  have order : P m ≤ d := lim.trans (by have := input.depth; omega)
  have small (t : ↥(other i)) : RatFunc.C (g t) ∈ opSet w m :=
    opSet_mono w sm (input.r_small t.val)
  have quart (b : T.Rows U) (hb : 0 < μ b) : QuartetsOn (opSet w (P m)) (χ b) := by
    have law := (positive_reading T U p test hU b hb).2
    intro q₀ h₀ q₁ h₁ q₂ h₂ q₃ h₃
    exact law _ (opSet_mono _ order h₀) _ (opSet_mono _ order h₁)
      _ (opSet_mono _ order h₂) _ (opSet_mono _ order h₃)
  have cov (u : Fluct.RowSample ↥(other i) D N) :
      ((Fluct.rowQuartet o h v).perturb (Fluct.rowDelta g D u)).covered (opSet w (P m)) g :=
    Fluct.row_covered (input.seed.trans sm) (mn.trans (input.many.trans sm)) small
      (fun _ hz => scalar_iff.mp hz) (input.changes.trans sm)
      (opSet_mono w sm input.o_small) (opSet_mono w sm input.h_small)
      (opSet_mono w sm input.v_small) u
  have moving : Fluct.RowDrift μ N D q g o h v χ (whole T U o v h p q) ε :=
    stable_perturb input sm st i ex.zero
  have posE := Sc.eps_pos input.alpha n
  have ge : 0 ≤ ε := mul_nonneg (by norm_num) posE.le
  have posT : 0 < (Sc.Θ α:ℝ) - 1 := by linarith only [Sc.theta_two input.alpha]
  have bound := Fluct.rows_bound μ (density_nn _ _ _) (density_sub T U support norm)
    (Sc.changes_pos input.alpha n) D q hq g (other_ne input.inj ex.zero)
    (other_inj input.inj i) nodes o h v hv χ (whole T U o v h p q) (whole_bounds hq)
    (opSet w (P m)) quart cov ge (Sc.a_pos input.alpha) posT moving G l
    (fun b hb => high_witness (p:=p) hq ex b hb)
  exact Sc.rows_gap input.alpha mn (by positivity) (profile_error input.alpha n) high bound

def Alternatives (r : H → k) (W : J → Witness H k) : Prop :=
  covers W 1 ∧ covers W 2 ∧
    (covers W 3 ∨ (5 ≤ Fintype.card H ∧ ∃ i j, Exception W r i j))

theorem no_abundant [Nontrivial H] (input : Inputs w d s α o v h r W S)
    (test : T.tests w d) (hU : U ⊆ T.expand w d)
    (support : ∀ i, i.1 ∉ U → f i = 0) (norm : rootNorm T f ≤ 1)
    (drift : Drift T h f w (E s) (Sc.eps α (Fintype.card H)))
    (hv : ∀ c : k, v ≠ RatFunc.C c * h) (alt : Alternatives r W) :
    ¬ThickRows T U o v h r p W S α f := by
  intro abund
  rcases alt with ⟨h1,h2,h3|⟨n,i,j,exc⟩⟩
  · exact regular_exclusion input test hU support norm drift abund h1 h2 h3
  · exact exceptional_exclusion input test hU support norm drift abund h1 h2 hv n exc

#print axioms exceptional_exclusion
#print axioms no_abundant
end ConcreteF.Row

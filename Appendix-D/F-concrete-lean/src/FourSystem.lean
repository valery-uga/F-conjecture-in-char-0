import FourOne

/-! Conjugation takes only a small increase in the allowed depth of the group tests. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E H P Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Horizontal
variable {T : Table Ground} {p u b s r w x n d v j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {F : Face}
    {a y c : Pt Ground} {h : Good a y c} {K : Size}

open LinearChild (Menu good active short)
variable {k : Menu p} {ok : good k}


open Counts (cutoffDepth error)
variable {z : Posn Ground} {star : Bool} {f : ↥(sites x) → T.Point → ℝ}

theorem test_depth (big : primeP ≤ x) (j : ℕ) (hg : small omegaK x m)
    (hz : small omegaK (cutoffDepth (jump (j+1410) x)) (m*z*m⁻¹)) :
    small omegaK (jump (j+1415) x) z := by
  let q := cutoffDepth (jump (j+1410) x)
  have xq : x ≤ q := ((jump (j+1410)).grows _).trans ((jump 23).grows _)
  have hq := (p100 big).trans xq
  have large : x+x+8+q+4+x+4 ≤ P q :=
    (show _ ≤ 10*q*q by
      have a := Nat.mul_le_mul_left (10*q) hq
      omega).trans (WordEst.extra hq)
  have cap : q ≤ jump (j+1411) x := jump_comp (by omega : 23 < j+1411) (by omega)
  have total := large.trans ((P_le_jump 0 _).trans
    (((jump 0).mono cap).trans (jump_comp (by omega : 0 < j+1415) (by omega))))
  have op := (hg.inv.mul hz).mul hg
  rw [show m⁻¹ * (m*z*m⁻¹) * m = z by group] at op
  exact op.mono total

theorem build_system (big : primeP ≤ x) (hg : small omegaK x m)
    (fam : Family T f (fun i => turned m star i.val x (jump (j+1415) x)) (error t/100)) :
    ∃ a : System T t x (j+1410) (fun _ => m) star (Subtype.val : ↥(sites x) → AllPlaces Ground),
      a.f = f := by
  obtain ⟨r,hr,dr⟩ := fam.motion
  have cost : ∑ i, |r i|^2 ≤ (error t/100)^2 := by simpa only [sq_abs] using hr
  refine ⟨⟨f,fun i => |r i|,fun _ => abs_nonneg _,fam.size,cost,?_,fun _ => hg,fun i => i.2⟩,rfl⟩
  intro i
  refine ⟨fam.finite i,fam.pos i,?_⟩
  intro y h small
  exact (dr i _ (Finset.mem_image.mpr ⟨y,test_mem.mpr ⟨test_depth big j hg small,h⟩,rfl⟩)).trans
    (le_abs_self _)

theorem coord_small (le : p+22 ≤ x) (k : Menu p) (ok : good k) (i) :
    small omegaK x ((Colors.face k ok).coord i) := by
  have sm := SecondChart.small_gT ok (short _ le_rfl) (short _ le_rfl) (short _ le_rfl)
  fin_cases i
  · exact sm.mono (by omega)
  · have v := (sm.mul (star_small true)).mono le
    rw [show gT ok * starChart true = west ok by simp [starChart,west,mul_assoc]] at v
    exact v
  exact (sm.mul (star_small false)).mono le

#print axioms build_system
end ConcreteF.Windows.Observe


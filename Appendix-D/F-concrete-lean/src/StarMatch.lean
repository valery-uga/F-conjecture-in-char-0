import StarSync

/-! The constant and homothety tests required for adjoining a pole. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P H Size)
open RationalSections.Localization (placeNorm AllPlaces)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 advance planeLevel planeOut planeSeed planeCost)
variable {T : Table Ground} {p u s d n r : ℕ} {η : ℝ}
    {f : ↥(sites s) → T.Point → ℝ}

variable {b : ℕ}
open ConcreteF.JointWindow (UnitVector Across)
open Regular (DoubleDelayed emptyAt)
open Regular (highLevel color_conflict initialRate)
open Signed (atCore)
variable {K : Size} {g : ↥(sites r) → T.Point → ℝ}

def starIndex (u : ℕ) := jump 585 u

theorem star_level (big : primeP ≤ u) :
    loss (starIndex u) ≤ loss (P (horCost u)) ∧ loss (starIndex u) ≤ planeOut (poleSeed u) := by
  have hi := big.trans ((jump 580).grows u)
  have up : jump 135 (poleSeed u) ≤ starIndex u := jump_comp (by decide) (by decide)
  have l : Regular.stage (planeSeed (poleSeed u)) ≤ starIndex u :=
    (jump_comp (by decide : 3 < 135) (by decide : 130 < 135)).trans up
  have sq := hi.trans (((jump 130).grows _).trans ((jump 3).grows _))
  exact ⟨(WordEst.inv_mono (p100 sq) l).trans (pole_price big).1,
    WordEst.inv_mono (p100 (hi.trans ((jump 135).grows _))) up⟩

def chosen (T : Table Ground) (p u : ℕ) (f : ↥(sites r) → T.Point → ℝ)
    (v : ↥(sites r)) (i : T.Active) :=
  childAt T p i ∧ loss (starIndex u) ≤ atCore T (f v) i

theorem selected_pole (core : Core T) (big : primeP ≤ p) (pu : p ≤ u)
    (early : jump 1011 u ≤ b) (low : E (E b) ≤ r) (room : r ≤ actionDepth)
    {f : ↥(sites r) → T.Point → ℝ}
    (full : Family T f (fun i => tests false false i.val (rise K 10 r) (loss r)) (loss (E b)))
    (con : placed T 1 r (rise K 10 r) r (loss (E b)) g)
    (cov : mass T.wt (emptyAt T (childAt T p) g (planeOut (poleSeed u))) ≤ 20*loss u) :
    Tracks T (chosen T p u f) g (loss (starIndex u)) (21*loss u) := by
  have hi := big.trans pu
  have cap : jump 1000 (starIndex u) ≤ b :=
    (jump_comp (by decide : 1000 < 1011) (by decide : 585 < 1011)).trans early
  have up := (jump 585).grows u
  have q : primeP ≤ starIndex u := hi.trans up
  have hb := q.trans (((jump 1000).grows _).trans cap)
  have br := (E.grows b).trans ((E.grows _).trans low)
  have hr := hb.trans br
  have nn := (pos (hb.trans (E.grows _))).le
  have fee : loss (E b) ≤ initialRate (starIndex u) := WordEst.inv_mono
    (p100 (q.trans ((jump 1000).grows _))) (cap.trans (E.grows _))
  have dep : E (E r) ≤ rise K 10 r :=
    (Price.budget (E_le_jump 0 _)).trans ((jump_order (by decide : 1 ≤ 10) _).trans (rise_ge K _ _))
  have test : placed T 1 r (E (E r)) r (initialRate (starIndex u)) f := by
    refine Family.relax T full nn fee ?_
    intro i y h
    obtain ⟨s,m,n,rfl⟩ := (placeShifts_mem _ _).mp h
    rw [Row.motion,mul_one]
    have z : C (0:Ground) ∈ opSet omegaK (E (E r)) := by rw [map_zero]; exact opSet_zero _ _
    have nn : placeNorm i.val 0 ≤ loss r := by rw [map_zero]; exact (pos hr).le
    exact test_mem.mpr ⟨small_translation (opSet_mono _ dep m),translation_motion (pos hr).le
      (d:=E (E r)) (mem_box.mpr ⟨0,0,s,by simp [poly],by simp,z,z,m,nn,nn,n _ (Finset.mem_singleton_self _)⟩)⟩
  have right : placed T 1 r (E (E r)) r (initialRate (starIndex u)) g :=
    Family.relax T con nn fee (fun _ => Signed.add_mono _ _ dep (primeP_prime.pos.trans_le hr) le_rfl)
  have c := color_conflict core q (cap.trans br) room test right
  have lev : highLevel (starIndex u) ≤ loss (starIndex u) :=
    WordEst.inv_mono (p100 q) ((jump 200).grows _)
  have l : loss (starIndex u) ≤ loss u := WordEst.inv_mono (p100 hi) up
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cov c).trans (by linarith only [l]))
  rintro i ⟨v,⟨on,hv⟩,bad⟩
  by_cases h : ∃ w, planeOut (poleSeed u) ≤ atCore T (g w) i
  · obtain ⟨w,hw⟩ := h
    have ok := (star_level hi).2.trans hw
    exact Or.inr ⟨on.2.mono (plane_mono (pu.trans up)),v,w,fun eq => bad.not_ge (eq.symm ▸ ok),
      lev.trans hv,lev.trans ok⟩
  exact Or.inl ⟨on,h⟩

#print axioms selected_pole
end ConcreteF.Windows.Observe

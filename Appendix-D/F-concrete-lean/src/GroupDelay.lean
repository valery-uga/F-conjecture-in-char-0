import GroupBoth

/-! The full quadratic family may be tested after a finite continuation. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd gT)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 bothAt emptyAt pad_cover)
variable {T : Table Ground} {p u b n d s r j : ℕ} {x y z : Pt Ground} {τ δ η : ℝ}
  {B : T.Active → Prop}

def Full (T : Table Ground) (B : T.Active → Prop) (r n : ℕ) (τ δ η : ℝ) :=
  ∃ f : ↥(sites r) → T.Point → ℝ,
    Family T f (fun i => tests false false i.val n (loss r)) η ∧ mass T.wt (emptyAt T B f τ) ≤ δ

theorem test_mono {v : RationalSections.Localization.AllPlaces Ground} {linear star : Bool}
    (big : primeP ≤ r) (le : r ≤ s) (dn : d ≤ n) :
    tests linear star v d (loss s) ⊆ tests linear star v n (loss r) := by
  intro g hg
  obtain ⟨sm,test⟩ := test_mem.mp hg
  exact test_mem.mpr ⟨sm.mono dn,weaken (WordEst.inv_mono (p100 big) le) test⟩

theorem Full.later (a : Full T B r n τ δ η) (big : primeP ≤ r) (le : r ≤ s) (dn : d ≤ n) :
    Full T B s d τ δ η := by
  obtain ⟨f,hf,ex⟩ := a
  exact ⟨_,hf.pad_to (siteMap le) (fun _ => test_mono big le dn),
    pad_cover le (fun _ h => h) le_rfl ex⟩

def FullDelayed (T : Table Ground) (B : T.Active → Prop) (j b : ℕ) (τ δ η : ℝ) :=
  ∀ (K : Size) (d : ℕ), b ≤ d → H j K d ≤ actionDepth →
    ∃ r, d ≤ r ∧ K r ≤ H j K d ∧ Full T B r (K r) τ δ η

theorem full_delay (core : Envelope T) (big : primeP ≤ p) (le : p ≤ u)
    (later : jump 1010 u ≤ b) (np : n+7 ≤ p) (h : Good x y z)
    (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (fee : 4*loss b ≤ η) :
    FullDelayed T (bothAt T p (gT h)) 1261 b (loss (advance2 (jump 210 u))) (144*loss u) η := by
  intro K d bd room
  have a : rise K (0+1260) d ≤ H 1261 K d := by
    rw [rise_eq]; exact ExplicitCurve.levels_mono (by decide) _ _
  obtain ⟨r,dr,c,f,hf,miss⟩ := Regular.full_pair K core big le (later.trans bd) np h hx hy hz
    (a.trans room)
  have bp := (big.trans le).trans (((jump 1010).grows _).trans later)
  have price := (mul_le_mul_of_nonneg_left (WordEst.inv_mono (p100 bp) bd)
    (by norm_num : (0:ℝ) ≤ 4)).trans fee
  have up : r ≤ advance5 r := (E.grows _).trans ((E.grows _).trans
    ((E.grows _).trans ((E.grows _).trans (E.grows _))))
  have cap : advance5 r ≤ jump 5 r :=
    (Price.budget (Price.budget (Price.budget (Price.budget (E_le_jump 0 _))))).trans
      (jump_order (by decide) _)
  have tail : K (advance5 r) ≤ rise K 0 (advance5 r) := by
    rw [rise_eq]; exact ExplicitCurve.pays_call _ _ _
  have total := tail.trans (((rise K 0).mono cap).trans
    ((rise_after K (by decide : 0 < 14) (by decide)).trans (c.trans a)))
  have family := raise_bound hf (mul_nonneg (by norm_num) (pos (bp.trans bd)).le) price
  exact ⟨_,dr.trans up,total,_,family.pad_to (siteMap up)
    (fun _ => test_mono (bp.trans (bd.trans (dr.trans up))) le_rfl tail),
    pad_cover up (fun _ h => h) le_rfl miss⟩

#print axioms full_delay
end ConcreteF.Windows.Observe

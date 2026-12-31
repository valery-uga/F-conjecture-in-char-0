import ReturnFace

/-! At most 486 times the initial error is lost in the four simultaneous bounds. -/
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


theorem simultaneous_at
    (z : Trio (frame T (gT h)) p s w n (commonLevel u) (45*loss u) (2*loss v))
    (big : primeP ≤ u) (bv : b ≤ v) (high : primeP ≤ b)
    (pw : primeP ≤ w) (wr : w ≤ r) (dn : d ≤ n)
    {f : ↥(sites s) → T.Point → ℝ}
    (fam : Family T f (fun i => tests false false i.val d (loss r)) (4*loss b))
    (cv : Tracks T (marked T (onFace T p (gT h)) u (rowVector z)) f
      (finalLevel u) (441*loss u)) :
    simultaneous T (onFace T p (gT h)) ⟨a,y,c,h⟩ s r d (finalLevel u) (486*loss u) (4*loss b) := by
  have h1 : loss v ≤ loss b := WordEst.inv_mono (p100 high) bv
  have price : 2*loss v ≤ 4*loss b := by linarith only [pos high,h1]
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos (high.trans bv)).le
  refine ⟨f,faceVectors z,fam,
    fun k => Family.relax T (face_vectors z k) nn price (fun i => turned_mono pw wr dn),?_⟩
  have lev : finalLevel u ≤ commonLevel u :=
    (WordEst.inv_mono (p100 (big.trans ((jump 610).grows _)))
      ((E.grows _).trans (E.grows _))).trans (return_rates big).2.2.2.2.1
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn (face_cover z) cv).trans_eq (by ring))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ l, commonLevel u ≤ atCore T (rowVector z l) i ∧
    ∀ k, commonLevel u ≤ atCore T (faceVectors z k l) i
  · obtain ⟨l,ok,all⟩ := hit
    exact Or.inr ⟨l,⟨on,ok⟩,lt_of_not_ge fun h => no ⟨l,h,fun k => lev.trans (all k)⟩⟩
  exact Or.inl ⟨on,hit⟩

theorem simultaneous_from_trio (core : ChartCore T) (big : primeP ≤ p)
    (pu : p+18 ≤ u) (low : jump 1010 (matchSeed u) ≤ b) (early : payStart b ≤ v)
    (vs : v ≤ s) (h : Good a y c) (ha : Bdd omegaK p a) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (z : Trio (frame T (gT h)) p s (insideWidth s) (rise (afterChart K) 1 (insideWidth s))
      (commonLevel u) (45*loss u) (2*loss v))
    (base : Affine T p u v n η) (nn : 0 ≤ η) (fee : η ≤ loss (payTwo b))
    (dep : rise (afterChart K) 10 s ≤ n) (room : n ≤ actionDepth) :
    ∃ r, s ≤ r ∧ K r ≤ n ∧
      simultaneous T (onFace T p (gT h)) ⟨a,y,c,h⟩ s r (K r) (finalLevel u) (486*loss u) (4*loss b) := by
  have hi := big.trans (by omega : p ≤ u)
  have ub := ((jump 610).grows _).trans (((jump 1010).grows _).trans low)
  have bv := ((jump 400).grows _).trans early
  have sw : s ≤ insideWidth s := (E.grows _).trans ((E.grows _).trans (E.grows _))
  have uw := ub.trans (bv.trans (vs.trans sw))
  have hw := hi.trans uw
  have dh := after_depth K hw
  have cap := (Nat.le_add_right _ 3).trans dh
  have full := cap.trans ((inside_price K _).trans dep)
  have pole := opSet_mono _ ((by omega : p+3 ≤ u).trans uw) (SecondChart.pole_mem ha hy hc)
  have fam := original_family hw ((E.grows _).trans ((rise K 851).grows _)) dh pole z.family
  obtain ⟨r,wr,kr,f,hf,cv⟩ := return_main K core big pu low early vs (E.mono sw)
    h ha hy hc face_shared fam (face_main z) base nn fee full (full.trans room)
  have rr := (E.grows _).trans wr
  exact ⟨r,sw.trans rr,kr.trans full,simultaneous_at z hi bv (hi.trans ub) hw rr (kr.trans cap) hf cv⟩

#print axioms simultaneous_from_trio
end ConcreteF.Windows.Observe


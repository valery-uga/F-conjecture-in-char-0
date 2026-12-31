import FourPrice

/-! Pass from regularity on both planes to active ordered triples. -/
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


def FourAt (T : Table Ground) (p x n : ℕ) (k : Menu p) (ok : good k) :=
  simultaneous T (active T k) (Colors.face k ok) x x n
    (loss (observerLevel p)) (loss (fine p)) (Counts.error (observationTime p)/100)

theorem face_exception (core : Core T) (big : primeP ≤ p) (paid : coreRadius p ≤ actionDepth)
    (k : Menu p) (ok : good k) :
    mass T.wt (fun i => active T k i ∧ ¬onFace T (coreRadius p) (gT ok) i) ≤ 32*loss (jump 30 p) := by
  have late : jump 104 (jump 30 p) ≤ coreRadius p := jump_comp (by decide) (by decide)
  have price := LinearChild.branch core (big.trans ((jump 30).grows _)) ((jump 30).grows p) late paid k
  rw [LinearChild.selected k ok] at price
  refine (mass_mono T.wt_nn ?_).trans price
  rintro i ⟨on,no⟩
  refine ⟨on,fun sh => no ⟨sh.1,?_⟩⟩
  have eq : (frame T (gT ok)).colors (frameRow T (gT ok) i) = T.colors i ∘ gT ok :=
    funext (frame_colors T _ i)
  unfold childAt
  rw [eq]
  exact ⟨on.2.normalized,sh.2⟩

theorem one_face (core : Nested T) (big : primeP ≤ p) (pr : p ≤ r)
    (low : observationStart r ≤ b) (k : Menu p) (ok : good k)
    (K : Size) (room : H 1290 K b ≤ actionDepth) :
    ∃ x, b ≤ x ∧ K x ≤ H 1290 K b ∧ FourAt T p x (K x) k ok := by
  obtain ⟨le,pu,_,_,cost⟩ := plane_budget big
  obtain ⟨ub,_,fee⟩ := observation_budget big pr
  have high := big.trans le
  have up := (Nat.le_add_right _ 18).trans pu
  have cap := up.trans (((jump 1100).grows _).trans (ub.trans
    (low.trans (((H 1290 K).grows _).trans room))))
  have ex := face_exception core.env.charts.core big cap k ok
  obtain ⟨x,bx,kx,f,g,hf,hg,bad⟩ := common_width core high pu (ub.trans low) ok
    (short _ le) (short _ le) (short _ le) K room
  have hr := (big.trans pr).trans ((jump 1120).grows _)
  have rate := (mul_le_mul_of_nonneg_left (WordEst.inv_mono (p100 hr) low)
    (by norm_num : (0:ℝ) ≤ 4)).trans fee
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pos (hr.trans low)).le
  refine ⟨x,bx,kx,f,g,raise_bound hf nn rate,fun j => raise_bound (hg j) nn rate,?_⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn bad ex).trans cost)
  rintro i ⟨on,no⟩
  by_cases h : onFace T (coreRadius p) (gT ok) i
  · exact .inl ⟨h,no⟩
  exact .inr ⟨on,h⟩

#print axioms one_face
end ConcreteF.Windows.Observe


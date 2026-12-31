import ArchObserve

/-! The horizontal triangle in translated base coordinates and its three simultaneous families. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}


def chartAt (m : Posn Ground) : Fin 3 → Posn Ground :=
  ![m,m*starChart true,m*starChart false]

theorem chart_small (hm : small omegaK p m) (le : p+17 ≤ x) (k) :
    small omegaK x (chartAt m k) := by
  fin_cases k
  · exact hm.mono (by omega)
  · exact (hm.mul (star_small true)).mono le
  exact (hm.mul (star_small false)).mono le

def eligible (T : Table Ground) (p : ℕ) (m : Posn Ground) (i : T.Active) :=
  childAt (frame T m) p (frameRow T m i)

structure Call (T : Table Ground) (p : ℕ) (m : Posn Ground) (x n : ℕ) (τ δ η : ℝ) where
  f : Fin 3 → ↥(sites x) → T.Point → ℝ
  family : ∀ k, Family T (f k) (fun i => turned (chartAt m k) (Face.star k) i.val x n) η
  miss : mass T.wt (fun i => eligible T p m i ∧ ¬∃ l, ∀ k, τ ≤ atCore T (f k l) i) ≤ δ

theorem from_trio (z : Trio (frame T m) p s x n τ δ η) (sx : s ≤ x)
    (big : primeP ≤ x) (dn : d ≤ n) :
    Nonempty (Call T p m x d τ δ η) := by
  let f : Fin 3 → ↥(sites s) → T.Point → ℝ :=
    ![fromFrame T m z.main,fromFrame T m (z.side true),fromFrame T m (z.side false)]
  have fam (k) : Family T (f k) (fun i => turned (chartAt m k) (Face.star k) i.val x n) η := by
    fin_cases k
    · exact turned_child z.family
    · exact turned_star true (z.starred true)
    exact turned_star false (z.starred false)
  let e := siteMap sx
  refine ⟨⟨fun k => Positive.pad e (f k),
    fun k => (fam k).pad_to e (fun _ => turned_mono big le_rfl dn),?_⟩⟩
  have miss := z.miss
  rw [←frame_mass] at miss
  refine (mass_mono T.wt_nn ?_).trans miss
  rintro i ⟨on,no⟩
  refine ⟨on,?_⟩
  rintro ⟨l,h,all⟩
  apply no
  refine ⟨e l,?_⟩
  intro k
  rw [Positive.pad_in]
  fin_cases k
  · exact h
  · exact all true
  exact all false

theorem call (core : Nested T) (hm : small omegaK p m)
    (big : primeP ≤ p) (early : p+2 ≤ u) (low : jump 1011 u ≤ b)
    (j : ℕ) (room : jump (j+1416) b ≤ actionDepth) :
    ∃ x, b ≤ x ∧ jump (j+1415) x ≤ jump (j+1416) b ∧
      Nonempty (Call T p m x (jump (j+1415) x) (commonLevel u) (45*loss u) (2*loss b)) := by
  let K := jump (j+1415)
  have pay : rise K 1269 b ≤ jump (j+1416) b := by
    rw [rise_eq]
    exact Support.higher (by omega : 1269 ≤ j+1415) _
  have pb := (by omega : p ≤ u).trans (((jump 1011).grows _).trans low)
  have cap := pb.trans (((jump (j+1416)).grows _).trans room)
  obtain ⟨s,low',paid,⟨z⟩⟩ := trio (core.change _ (hm.mono cap)) big early low K (pay.trans room)
  have bs := (E.grows _).trans ((E.grows _).trans low')
  have up : s ≤ insideWidth s := (E.grows _).trans ((E.grows _).trans (E.grows _))
  have dep : K (insideWidth s) ≤ rise K 1 (insideWidth s) := by
    rw [rise_eq]; exact ExplicitCurve.pays_call _ _ _
  have upper : rise K 1 (insideWidth s) ≤ rise K 10 s :=
    ((rise K 1).mono (Price.budget (Price.budget (E_le_jump 0 _)))).trans
      (rise_after K (by decide) (by decide))
  exact ⟨_,bs.trans up,dep.trans (upper.trans (paid.trans pay)),
    from_trio z up (big.trans (pb.trans (bs.trans up))) dep⟩

#print axioms call
end ConcreteF.Windows.Arch


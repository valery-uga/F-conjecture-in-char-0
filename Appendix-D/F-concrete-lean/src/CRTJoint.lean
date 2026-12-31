import CRTNorm
import FROddLift
import LocalEightJoint

/-!
# Reduction of the movement hypotheses to bounded congruent pairs

Both points being tested belong to the unit ball at P. The first is a
representative chosen by the preceding lift, while the second may be a
fraction whose denominator is invertible in the local quotient. The
absolute value is the one used throughout the localization argument.
-/
open scoped NumberField Classical
open NumberField RationalSections
open RationalSections.LabelHeight (lin)
open RationalSections.Localization (PrimeOf placeNorm)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.CRT

variable {k V I : Type*} [Field k] [NumberField k] [Fintype I]

def shortPt (w : k) (d : ℕ) (x : Pt k) :=
  RatFunc.C x.1 ∈ opSet w d ∧ RatFunc.C x.2 ∈ opSet w d

def boundedPt (P : PrimeOf k) (x : Pt k) :=
  placeNorm (.inr P) x.1 ≤ 1 ∧ placeNorm (.inr P) x.2 ≤ 1

def closePt (P : PrimeOf k) (m : ℕ) (x y : Pt k) :=
  placeNorm (.inr P) (x.1-y.1) ≤ width P m ∧ placeNorm (.inr P) (x.2-y.2) ≤ width P m

/-- One local bound on every single bounded test. No union over the
points occurs in this premise. -/
def CongruenceLaw (P : PrimeOf k) (m : ℕ) (w : k) (d : ℕ)
    (wt : I → ℝ) (χ : I → RatFunc k → Fin 4) (e : ℝ) :=
  ∀ x y : Pt k, shortPt w d x → shortPt w d y →
    boundedPt P x → boundedPt P y → closePt P m x y →
    mass wt (fun i => χ i (lin x.1 x.2) ≠ χ i (lin y.1 y.2)) ≤ e

theorem fractionMovement {P : PrimeOf k} {m : ℕ} [NeZero m] {w : k} {d : ℕ}
    {wt : I → ℝ} {χ : I → RatFunc k → Fin 4} {e : ℝ}
    (L : QuotientLift (𝓞 k) k (R P m))
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
    (small : L.SmallLifts w d)
    (motion : CongruenceLaw P m w (d+5) wt χ e) :
    L.FractionMovement w (d+5) wt χ e := by
  intro x y hx hy reduce
  let a : Pt k := (L.emb (L.lift y.1), L.emb (L.lift y.2))
  have eq : L.ReducesPt a y := ⟨L.reduces_lift _, L.reduces_lift _⟩
  have ha : shortPt w (d+5) a :=
    ⟨opSet_mono _ (Nat.le_add_right _ _) (small _),
      opSet_mono _ (Nat.le_add_right _ _) (small _)⟩
  have ba : boundedPt P a :=
    ⟨reduces_bounded he hr eq.1, reduces_bounded he hr eq.2⟩
  have bx : boundedPt P x :=
    ⟨reduces_bounded he hr reduce.1, reduces_bounded he hr reduce.2⟩
  have close : closePt P m a x :=
    ⟨reduces_close he hr eq.1 reduce.1, reduces_close he hr eq.2 reduce.2⟩
  exact motion a x ha ⟨hx,hy⟩ ba bx close

section
variable [Fintype V] {p : ℕ} {w : OneField.field p}

theorem rate_816 (hp : p.Prime) (large : 2^816 < p) (P : PrimeOf (OneField.field p))
    (m : ℕ) [NeZero m] :
    nonunitRate (R P m) ≤ 1 / 2^816 := by
  have h : (2:ℝ)^816 ≤ (p:ℝ) := by exact_mod_cast large.le
  rw [one_div]
  exact (cyclotomic_rate hp P m).trans (inv_anti₀ (by positivity) h)

theorem cyclotomic_joint (hp : p.Prime) (large : 2^816 < p)
    (hw : IsPrimitiveRoot w (3*p))
    (π : V → PrimeOf (OneField.field p)) (m : V → ℕ)
    (hm : ∀ v, 0 < m v) (inj : Function.Injective π)
    {d : ℕ} (bound : liftDepth (3*p) (modulus π m) ≤ d)
    {S : Finset (RatFunc (OneField.field p))}
    {wt : I → ℝ} {χ : I → RatFunc (OneField.field p) → Fin 4}
    {W : V → I → ℝ} {e : V → ℝ}
    (law : ArrayLaw S wt χ) (size : opSet w (d+7) ⊆ S)
    (nonneg : ∀ i, 0 ≤ wt i) (pieces : ∀ v i, 0 ≤ W v i)
    (under : ∀ i, ∑ v, W v i ≤ wt i)
    (move : ∀ v, CongruenceLaw (π v) (m v) w (d+5) (W v) χ (e v)) :
    ∃ (L : ∀ v, QuotientLift (𝓞 (OneField.field p)) (OneField.field p) (R (π v) (m v)))
      (G : QuotientLift (𝓞 (OneField.field p)) (OneField.field p) ((v : V) → R (π v) (m v))),
     G.emb = algebraMap (𝓞 (OneField.field p)) (OneField.field p) ∧
     G.red = reduction π m ∧
     Joint G L w d S wt χ W e ∧
     (∀ v, (L v).FractionMovement w (d+5) (W v) χ (e v)) ∧
     ∀ v, nonunitRate (R (π v) (m v)) ≤ 1 / 2^816 := by
  obtain ⟨L,G,emb,rd,same,r,gs,ls⟩ := cyclotomic_lifts hp hw π m inj
  let _ : ∀ v, NeZero (m v) := fun v => ⟨(hm v).ne'⟩
  have joint : G.SmallLifts w d := fun t => opSet_mono _ bound (gs t)
  have local_small (v : V) : (L v).SmallLifts w d :=
    fun t => opSet_mono _ bound (ls v t)
  have frac (v : V) : (L v).FractionMovement w (d+5) (W v) χ (e v) := by
    have q : (L v).red = red (π v) (m v) := by
      ext x
      rw [r, rd, reduction_apply]
    exact fractionMovement _ ((same v).trans emb) q (local_small v) (move v)
  exact ⟨L,G,emb,rd,
    ⟨same,r,joint,local_small,law,size,nonneg,pieces,under,fun v => (frac v).integral⟩,
    frac,fun v => rate_816 hp large (π v) (m v)⟩

end

#print axioms fractionMovement
#print axioms cyclotomic_joint
end ConcreteF.CRT

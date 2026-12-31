import GroupMain

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts (cutoffDepth)

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
open Regular
open LinearChild (loss pos Menu active)
open RationalSections.Localization (PrimeOf)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
variable {s w p r k b n : ℕ} {π : J → PrimeOf Ground} {A : J → T.Active → Prop}
    {d : Face} {m : Menu p} {τ : ℝ}

abbrev GroupPack (T : Table Ground) (t x j0 s : ℕ) (d : Face) :=
  Pack T t x j0 (fun _ => d) (Subtype.val : ↥(sites s) → AllPlaces Ground)

def missed (T : Table Ground) (m : Menu p) (a : GroupPack T t x j0 s d)
    (τ : ℝ) (u : T.Active) := active T m u ∧ ¬ ∃ l, a.cover τ l u

theorem match_rows (env : Envelope T) (a : ColorInput T p r k π A)
    (f : GroupPack T t x j0 s d) (rs : r ≤ s) (sx : s ≤ x) (xb : x ≤ b)
    (qw : fine p ≤ w) (wt : jump 1000 w ≤ t) (tx : t ≤ x)
    (th : loss w ≤ τ)
    (old : E (E b) ≤ jump k r) (new : E (E b) ≤ cutoffDepth (jump j0 x))
    (aff : Affine T p (fine p) b n (initialRate w)) (en : E (E b) ≤ n)
    (miss : mass T.wt (missed T m f τ) ≤ loss (fine p)) :
    ∑ j, mass T.wt (fun u => A j u ∧ active T m u ∧
      ¬(Select.pack f a.inj sx).cover τ j u) ≤ 4*loss (fine p) := by
  have rb := rs.trans (sx.trans xb)
  have sb := sx.trans xb
  have core := env.charts.core
  have pw := ((jump 20).grows _).trans qw
  have bw := a.big.trans pw
  have bx := a.big.trans (((jump 1000).grows _).trans (a.low.trans (rs.trans sx)))
  have fee := WordEst.inv_mono (p100 (a.big.trans ((jump 1000).grows _))) ((jump 1000).mono pw)
  have one := a.refine_place core rb old aff en (inv_nonneg.mpr (Nat.cast_nonneg _)) fee
  have fit := ((E.grows b).trans (E.grows _)).trans (old.trans a.paid)
  have early : jump 1000 w ≤ b := wt.trans (tx.trans xb)
  have test : placed T 1 b (E (E b)) b (initialRate w) aff.f :=
    Positive.Family.relax T aff.const (inv_nonneg.mpr (Nat.cast_nonneg _)) le_rfl
      (fun _ => Signed.add_mono _ _ en (primeP_prime.pos.trans_le (bx.trans xb)) le_rfl)
  have c := color_conflict core bw early fit test
    ((f.main.constant bw wt).lift sb (primeP_prime.pos.trans_le bx) xb new)
  let B := fun j u => A j u ∧ active T m u ∧ Colors.sees T (fine p) aff.f (π j) u ∧
      ¬(Select.pack f a.inj sx).cover τ j u
  have dis : ∀ u j l, B j u → B l u → j = l :=
    fun u j l h v => a.disjoint u j l h.1 v.1
  have charge := mass_or T.wt_nn miss c
  have part : ∑ j, mass T.wt (B j) ≤ loss (fine p) + loss w := by
    refine le_trans ?_ charge
    suffices ∀ Q : T.Active → Prop, (∀ u j, B j u → Q u) →
        ∑ j, mass T.wt (B j) ≤ mass T.wt Q by
      apply this
      rintro u j ⟨_,ac,⟨l,eq,lvl⟩,no⟩
      by_cases hit : ∃ v, f.cover τ v u
      · obtain ⟨v,hv⟩ := hit
        refine Or.inr ⟨ac.1.mono (plane_mono pw),l,siteMap sb v,?_,?_,?_⟩
        · intro same
          apply no
          exact Select.covered f a.inj sx (by rw [same] at eq; exact eq) hv
        · exact (WordEst.inv_mono (p100 ((a.big.trans ((jump 20).grows _)).trans
            ((jump 200).grows _))) ((jump 200).mono qw)).trans lvl
        rw [pad_in]
        exact (WordEst.inv_mono (p100 bw) ((jump 200).grows _)).trans (th.trans hv.1)
      exact Or.inl ⟨ac,hit⟩
    intro Q inc
    simpa only [flag_true True.intro,mul_one] using
      PoleData.move_disjoint T.wt T.wt T.wt_nn B dis Q (fun _ => True)
        (fun _ => ⟨id,Function.injective_id,fun _ => le_rfl,fun u j _ h => inc u j h⟩)
  have cost := add_le_add one part
  rw [← Finset.sum_add_distrib] at cost
  have ww : loss w ≤ loss (fine p) := WordEst.inv_mono (p100 (a.big.trans ((jump 20).grows _))) qw
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (cost.trans (by linarith only [ww]))
  refine (mass_mono T.wt_nn ?_).trans (mass_union_le T.wt_nn _ _)
  rintro u ⟨h,ac,no⟩
  by_cases l : Colors.sees T (fine p) aff.f (π j) u
  · exact Or.inr ⟨h,ac,l,no⟩
  exact Or.inl ⟨h,l⟩

#print axioms match_rows
end ConcreteF.Windows.Observe

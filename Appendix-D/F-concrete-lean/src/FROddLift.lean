import FROddTransfer
import LocalHesseArray
import LocalEightArrayLines

/-!
# Global Hesse lines and motion under reduction

All incidence arguments in this file refer to the original characteristic
zero labels. The reduced labels are used only for comparing their colors.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Localization
noncomputable section
namespace ConcreteF.Final

variable {k O R I : Type*} [Field k] [CommRing O] [CommRing R] [Fintype I]
    {S : Finset (RatFunc k)} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}

theorem line_rule_for_placement {z : k} {a b : Hesse → k} {c : RatFunc k → Fin 4}
    (hz : z^3 = 1) (nz : z ≠ 1)
    (charted : chart (column z) a b) (inj : Function.Injective a)
    (hl : ∀ i, Rows.list a b i ∈ S) (rule : LinesOn S c) :
    HesseLineRule (c ∘ Rows.list a b) := by
  rw [hesse_line_rule_iff]
  intro T hT i hi j hj r hr ci cj cr
  have m := (hesse_incidence z hz nz a b charted inj T (twelve_design.1 _ hT).ge).mpr
    ⟨T,hT,by rfl⟩
  obtain ⟨t,h⟩ := hesse_meeting_ray m hi
  have onLine (l : Hesse) (hl' : l ∈ T) :
      Rows.list a b i + RatFunc.C (a l - a i) * rayU t = Rows.list a b l :=
    (add_comm _ _).trans (h l hl')
  apply rule (Rows.list a b i) (rayU t) (a i - a i) (a j - a i) (a r - a i)
  · rw [onLine i hi]; exact hl i
  · rw [onLine j hj]; exact hl j
  · rw [onLine r hr]; exact hl r
  · rw [onLine i hi]; exact ci
  · rw [onLine j hj]; exact cj
  · rw [onLine r hr]; exact cr

theorem ArrayLaw.draw_line_rule (law : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    {z : k} {M : Mat3 k} (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hl : ∀ i, drawLabels z M i ∈ S) (i : I) (hi : 0 < wt i) :
    HesseLineRule (χ i ∘ drawLabels z M) :=
  line_rule_for_placement hz ne (draw_chart hz ne hm) (draw_injective hm) hl
    (law.lines hw i hi)

theorem ArrayLaw.draw_line_rule_ops (law : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    {w z : k} {d : ℕ} {M : Mat3 k} (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hs : opSet w (d+7) ⊆ S)
    (ez : RatFunc.C z ∈ opSet w d) (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d)
    (i : I) (hi : 0 < wt i) :
    HesseLineRule (χ i ∘ drawLabels z M) :=
  law.draw_line_rule hw hz ne hm (fun j => hs (draw_mem_ops ez em j)) i hi

namespace QuotientLift

/-- The small-motion requirement at one place for a bounded list of
rational points whose denominators are units there. A good pair shares
the same residue. One of the two lifts is the specified representative. -/
def FractionMovement (L : QuotientLift O k R) (w : k) (d : ℕ)
    (wt : I → ℝ) (χ : I → RatFunc k → Fin 4) (e : ℝ) : Prop :=
  ∀ (x : Pt k) (y : Pt R), RatFunc.C x.1 ∈ opSet w d → RatFunc.C x.2 ∈ opSet w d →
    L.ReducesPt x y →
    mass wt (fun i => χ i (L.label y) ≠ χ i (lin x.1 x.2)) ≤ e

variable {w : k} {d : ℕ} {L : QuotientLift O k R} {e : ℝ}

theorem FractionMovement.integral (h : L.FractionMovement w d wt χ e) :
    L.Movement w d wt χ e := by
  intro x hx
  exact h (L.emb x.1, L.emb x.2) (L.down x) hx.1 hx.2
    ⟨L.reduces_emb x.1,L.reduces_emb x.2⟩

theorem FractionMovement.mono {d' : ℕ} (h : L.FractionMovement w d wt χ e)
    (hle : d' ≤ d) : L.FractionMovement w d' wt χ e :=
  fun x y hx hy r => h x y (opSet_mono w hle hx) (opSet_mono w hle hy) r

variable [Nontrivial R]

theorem FractionMovement.draw (h : L.FractionMovement w (d+5) wt χ e)
    {z : O} {M : Mat3 O}
    (hm : retained (L.red z) (L.red.mapMatrix M))
    (ez : RatFunc.C (L.emb z) ∈ opSet w d)
    (em : ∀ i j, RatFunc.C (L.emb (M i j)) ∈ opSet w d)
    (j : Hesse) :
    mass wt (fun i => χ i (drawLabels (L.emb z) (L.emb.mapMatrix M) j) ≠
      L.colors (χ i) (drawPt (L.red z) (L.red.mapMatrix M) j)) ≤ e := by
  have sq := drawPt_mem_ops (M := L.emb.mapMatrix M) ez em j
  have r := h _ _ sq.1 sq.2 (reduces_draw hm j)
  simpa only [drawLabels_eq, lin, colors, Function.comp_apply, ne_comm] using r

end QuotientLift

#print axioms ArrayLaw.draw_line_rule_ops
#print axioms QuotientLift.FractionMovement.integral
#print axioms QuotientLift.FractionMovement.draw
end ConcreteF.Final

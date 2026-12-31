import TagAffineAxis

/-! Disjoint events for a whole earlier plane. Their meaning is independent
of all later tests of individual translation directions. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x r u j : ℕ}

def initialRate (p : ℕ) := loss (jump 1000 p)
structure Tags (T : Table Ground) (p j : ℕ) where
  r : ℕ
  low : jump 1000 p ≤ r
  cap : jump (j+5) r ≤ jump (j+1200) p
  supply : Affine T p p r (jump (j+5) r) (initialRate p)

theorem tags (j : ℕ) (env : Envelope T) (big : primeP ≤ p) (room : jump (j+1200) p ≤ actionDepth) :
    Nonempty (Tags T p j) := by
  have cap : jump ((j+5)+1110) (jump 1000 p) ≤ jump (j+1200) p :=
    jump_comp (by omega) (by omega)
  obtain ⟨r,low,dep,⟨supply⟩⟩ := affine env (j+5) big le_rfl
    (jump_order (by decide : 107 ≤ 1000) _) le_rfl (cap.trans room)
  exact ⟨⟨r,low,dep.trans cap,supply⟩⟩

namespace Tags
variable (a : Tags T p j)

def high (i : T.Active) (v : ↥(sites a.r)) := highLevel p ≤ atCore T (a.supply.f v) i

def part (v : PrimeOf Ground) (i : T.Active) :=
  Cert (plane p) (T.colors i) ∧ ∃ e : ∃ l, a.high i l, e.choose.val = Sum.inr v

theorem unique {v w : PrimeOf Ground} {i : T.Active} (left : a.part v i) (right : a.part w i) :
    v = w := by
  obtain ⟨e,a1⟩ := left.2
  obtain ⟨_,a2⟩ := right.2
  exact Sum.inr.inj (a1.symm.trans a2)

theorem at_place {v : PrimeOf Ground} {i : T.Active} (hit : a.part v i) :
    ∃ l, l.val = Sum.inr v ∧ a.high i l := by
  obtain ⟨e,eq⟩ := hit.2
  exact ⟨_,eq,e.choose_spec⟩

theorem refreshed (core : Core T) (big : primeP ≤ p) (paid : p ≤ depth 800010)
    (au : a.r ≤ u) (ur : jump 20 u ≤ r) (room : E (E r) ≤ jump (j+5) a.r)
    (b : Affine T p p r (jump 25 r) (loss (jump 20 u))) :
    mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i))
      (Positive.pad (siteMap (au.trans (((jump 20).grows _).trans ur))) a.supply.f) b.f
      (highLevel p)) ≤ allowance := by
  have hi := big.trans ((jump 200).grows p)
  have ab := a.low.trans au
  have ru := ((jump 20).grows _).trans ur
  have rr := au.trans ru
  have up := (jump_order (by decide : 200 ≤ 1000) p).trans (ab.trans ru)
  have cap : jump 200 p ≤ depth 999993 :=
    ((jump 200).mono paid).trans (jump_depth (by decide) (by decide))
  have first : Initial.input (jump 200 p) ≤ jump 1000 p :=
    jump_comp (by decide : 10 < 1000) (by decide : 200 < 1000)
  have good := (big.trans ((jump 1000).grows _))
  have l : Price.limit (jump 200 p) ≤ r :=
    ((E.grows _).trans (E.grows _)).trans ((Price.tests_le _).trans
      ((jump_order (by decide : 6 ≤ 10) _).trans (first.trans (ab.trans ru))))
  have dr := (WordEst.inv_mono (p100 (hi.trans ((jump 10).grows _))) first).trans (Initial.input_fee hi)
  have now := (WordEst.inv_mono (p100 good) (ab.trans ((jump 20).grows _))).trans dr
  have early := (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 big)).trans ((P_le_jump 200 _).trans (P.grows _)))
  have dep : E (E r) ≤ jump 25 r :=
    (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide) _)
  have right : placed T 1 r (E (E r)) r (loss (jump 20 u)) b.f :=
    Positive.Family.relax T b.const (pos (good.trans (ab.trans ((jump 20).grows _)))).le le_rfl
      (fun _ => Signed.add_mono _ _ dep (primeP_prime.pos.trans_le (hi.trans up)) le_rfl)
  exact compare_sites core hi cap le_rfl (top hi) l (primeP_prime.pos.trans_le (hi.trans up)) le_rfl
    ((plane_depth p).trans (opSet_mono _ early)) (plane_linear p) (opSet_one _ _)
    ⟨0,1,by simp [lin]⟩ one_ne_zero
    (pad_move rr (good.trans a.low) rr room (pos good).le dr a.supply.const)
    (raise_bound right (inv_nonneg.mpr (Nat.cast_nonneg _)) now)

#print axioms refreshed
end Tags
end ConcreteF.Windows.Regular

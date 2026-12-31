import ObserveParentAll

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E)
variable {B m : ℕ} {v : AllPlaces Ground} {s : Ground} {star : Bool}
variable {N i M n H K : ℕ} {e a L : ℝ} {s : Schedule N}
    {T : Table Ground} {J : Type} [Fintype J] {D : J → Chart T}
    {U : Finset (Posn Ground)}

open RationalSections.Compactness (Paint)
variable {F : J → Chart T}
open ConcreteF.SecondChart
open RationalSections.LabelHeight
variable {d : J → Face}
variable {G : Rows T J U → Prop} {τ : ℝ}

theorem Parent.result (h : Parent D d (s.B (i+1))) (p : Profiles D s i e)
    (c : Children D d s i e U)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (la : L ≤ a) (one : a ≤ 1)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (inc : ∀ b, G b → old D d U b) (ht : 0 < τ)
    (high : ∀ k b, G b → τ ≤ weightAt (c.full k) U b)
    (ht1 : τ ≤ 1) (base : ∀ b, G b → τ ≤ weightAt D U b)
    (k : Fin 3) (u : J → RatFunc Ground) (fit : ∀ j, u j ∈ (D j).tests s i) :
    mass (volume T J U) (fun b => G b ∧ ¬event D U (fun _ => (k,k.succ)) u b) ≤
      132*Real.sqrt (Real.sqrt a)/τ^3 := by
  obtain ⟨g⟩ := grid_exists (x:=E (s.B (i+1)))
    ((s.big _).trans (E.grows _)) (r.base.size.trans ((E.grows _).trans (ExplicitCurve.P.grows _)))
  have emp := p.mean_rows supp norm r.base.nonneg r.base.unit r.base.msize r.base.nsize
    r.base.num r.base.powers (TriEnergy.Tree.equalLaw_law r.base.count)
    (fun _ => le_rfl) (inv_nonneg.mpr (Nat.cast_nonneg _)) (r.base.price.trans la)
    (fun _ => (k,k.succ)) (fun j l => C (g.value l)*(d j).side)
    (h.near p r.base g) (fun j _ _ ne => h.general r.base g j ne)
  have cmp := p.compare supp norm r.base.nonneg r.pos r.ramp (fun _ => (k,k.succ)) u fit
  exact Fluct.observation_bound (volume_nn T J U) (f:=weightAt D U)
    ((density_total supp).trans_le norm) r.pos one ht ht1 G base
    (fun b => (p.freq_range (fun _ => (k,k.succ)) b).2) (TriEnergy.Tree.equalLaw_law r.base.count)
    (fun b l => event D U (fun _ => (k,k.succ)) (fun j => C (g.value l)*(d j).side) b)
    (fun l => h.all p c supp norm r la one core within inc ht high g l k) emp cmp

#print axioms Parent.result
end ConcreteF.Windows.Observe.Horizontal

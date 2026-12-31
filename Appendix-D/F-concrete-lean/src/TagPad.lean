import TagMatchRows

/-! Common place sets and precision changes for joint comparisons. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family pad_in singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {s t d n r w : ℕ} {τ δ η θ : ℝ} {f : ↥(sites s) → T.Point → ℝ}
    {A B : T.Active → Prop}

theorem pad_cover (le : s ≤ t) (inc : ∀ i, B i → A i) (lt : θ ≤ τ)
    (a : mass T.wt (emptyAt T A f τ) ≤ δ) :
    mass T.wt (emptyAt T B (Positive.pad (siteMap le) f) θ) ≤ δ := by
  refine (mass_mono T.wt_nn ?_).trans a
  exact fun i h => ⟨inc i h.1,fun ⟨v,hv⟩ => h.2
    ⟨siteMap le v,by rw [pad_in]; exact lt.trans hv⟩⟩

theorem pad_scalar {D : Groundˣ → Posn Ground} (le : s ≤ t)
    (high : primeP ≤ w) (wr : w ≤ r) (dep : d ≤ n)
    (nn : 0 ≤ η) (err : η ≤ δ) (a : Family T f (scalarsAt D s w n) η) :
    Family T (Positive.pad (siteMap le) f) (scalarsAt D t r d) δ :=
  Positive.Family.pad_to (raise_bound a nn err) (siteMap le)
    (fun v => scalar_narrow high wr dep v)

theorem pad_move {h : RatFunc Ground} (le : s ≤ t)
    (high : primeP ≤ w) (wr : w ≤ r) (dep : d ≤ n)
    (nn : 0 ≤ η) (err : η ≤ δ) (a : placed T h s n w η f) :
    placed T h t d r δ (Positive.pad (siteMap le) f) :=
  raise_bound (a.lift le (primeP_prime.pos.trans_le high) wr dep) nn err

theorem pad_constant (le : s ≤ t) (high : primeP ≤ w) (wr : w ≤ r) (dep : d ≤ n)
    (nn : 0 ≤ η) (err : η ≤ δ) (a : Family T f (singles moveConst (sites s) n w) η) :
    Family T (Positive.pad (siteMap le) f) (singles moveConst (sites t) d r) δ :=
  Positive.Family.pad_to (raise_bound a nn err) (siteMap le)
    (fun v => Signed.add_mono _ {v.val} dep (primeP_prime.pos.trans_le high) wr)

theorem keep_constant (nn : 0 ≤ η) (a : Family T f (centered s w n) η) :
    Family T f (singles moveConst (sites s) n w) η :=
  Positive.Family.relax T a nn le_rfl
    (fun _ => Finset.subset_union_left.trans Finset.subset_union_left)

#print axioms pad_constant
end ConcreteF.Windows.Regular

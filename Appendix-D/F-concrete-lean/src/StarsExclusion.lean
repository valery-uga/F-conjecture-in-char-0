import StarsProfileLine
import StarsHeavy
import StarsScalars

/-!
# Exclusion on a regular set of rows

Note H §3-4. The label and motion budget s accounts for the prescribed
rows, marks, and lengths of the averaging experiments. The allowed
translation range reaches depth E(s), independently of which of the
candidate scales succeeds.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row

variable {k H J Y : Type*} [Field k] [Fintype H] [Fintype J] [Fintype Y]

/-- Fixed data of the two counting experiments. In the application
the points S are the (distinct) members of Stars.marks. -/
structure Inputs (w : k) (d s : ℕ) (α : ℝ) (o v h : RatFunc k) (r : H → k)
    (W : J → Witness H k) (S : Y → Spot H k) : Prop where
  alpha : α ∈ Set.Ioc (0:ℝ) 1
  seed : 100 ≤ s
  depth : E s + 3 ≤ d
  many : Fintype.card H ≤ s
  steps : Sc.steps α (Fintype.card H) ≤ s
  changes : Sc.changes α (Fintype.card H) ≤ s
  r_small : ∀ i, RatFunc.C (r i) ∈ opSet w s
  o_small : o ∈ opSet w s
  v_small : v ∈ opSet w s
  h_small : h ∈ opSet w s
  w_small : ∀ j, RatFunc.C (W j).t ∈ opSet w s
  s_small : ∀ y, RatFunc.C (S y).t ∈ opSet w s
  inj : Function.Injective r
  few : Fintype.card J ≤ 8
  fib : ∀ i, (Finset.univ.filter fun y => (S y).r = i).card ≤ 2

variable {T : Table k} {U : Finset (Posn k)}
  {o v h : RatFunc k} {r : H → k} {p : Paint}
  {w : k} {s m d : ℕ} {f : T.Point → ℝ} {α : ℝ}
  {W : J → Witness H k} {S : Y → Spot H k}

def ThickRows (T : Table k) (U : Finset (Posn k)) (o v h : RatFunc k)
    (r : H → k) (p : Paint) (W : J → Witness H k) (S : Y → Spot H k)
    (α : ℝ) (f : T.Point → ℝ) : Prop :=
  99*α/100 ≤ mass (density T U f) (fun b =>
    Seen (color T U o v h r p) W b ∧ Crowded (color T U o v h r p) S (Sc.M α) b)

/-- Either branch must give many points in the third color, along
with the full profile drift needed in the fluctuation estimate. -/
theorem high_rows [Nontrivial H] (input : Inputs w d s α o v h r W S)
    (test : T.tests w d) (hU : U ⊆ T.expand w d)
    (support : ∀ i, i.1 ∉ U → f i = 0) (norm : rootNorm T f ≤ 1)
    (drift : Drift T h f w (E s) (Sc.eps α (Fintype.card H)))
    (abund : ThickRows T U o v h r p W S α f)
    (h1 : covers W 1) (h2 : covers W 2) :
    ∃ m : ℕ, s ≤ m ∧ P m ≤ E s ∧
      ∃ q : ↥(scalars w m) → ℝ, IsLaw q ∧
        let X := color T U o v h r p
        let μ := density T U f
        let pr := profile Subtype.val X q
        Stable T U X μ Subtype.val q (scalars w (P m)) (Sc.eps α (Fintype.card H)) ∧
        (∀ c, covers W c → Counts μ pr W (Sc.a α) c) ∧
        4*α/5 ≤ mass μ (fun b => High W (Sc.a α) (Sc.Θ α) (freq pr b)) := by
  let n := Fintype.card H
  let μ := density T U f
  let X := color T U o v h r p
  have ha := input.alpha
  have hb := Sc.eps_pos ha n
  have nn := density_nn T U f
  have sub := density_sub T U support norm
  obtain ⟨m,sm,lim,q,hq,st⟩ :=
    select T U o v h r p support norm input.seed (Sc.steps_pos ha n) input.steps hb (Sc.steps_bound ha n) drift
  let pr := profile Subtype.val X q
  have h₀ := input.seed.trans sm
  have hm := input.many.trans sm
  have hr (i) := opSet_mono w sm (input.r_small i)
  have lines := onLines_actual T U o v h r p test hU h₀ hm hr
    (opSet_mono w sm input.o_small) (opSet_mono w sm input.v_small)
    (opSet_mono w sm input.h_small) ((Nat.add_le_add_right lim 3).trans input.depth) f
  have good := Stable.rests T U o v h r p support norm hb h₀ hm hr st
  have ct (c) (cov : covers W c) : Counts μ pr W (Sc.a α) c :=
    controlled r input.inj _ X μ nn sub q hq W (Sc.a_in ha)
      (mul_nonneg (by norm_num) hb.le) (Sc.variance ha n) good lines c cov
  have cp := Stable.comparison T U o v h r p support norm hb (Sc.a_pos ha) lim hq st drift
  refine ⟨m,sm,lim,q,hq,st,ct,?_⟩
  exact heavy μ nn sub X pr (profile_Icc _ _ _ hq) W S (scalars w m)
    ha rfl (Sc.theta_one ha) (Sc.large ha) (Sc.b_nn ha n) (Sc.b_tiny ha n)
    (Sc.b_small ha n) input.few input.fib
    (fun j => scalar_iff.mpr (opSet_mono w sm (input.w_small j)))
    (fun y => scalar_iff.mpr (opSet_mono w sm (input.s_small y)))
    cp abund (ct 1 h1) (ct 2 h2)

theorem regular_exclusion [Nontrivial H] (input : Inputs w d s α o v h r W S)
    (test : T.tests w d) (hU : U ⊆ T.expand w d)
    (support : ∀ i, i.1 ∉ U → f i = 0) (norm : rootNorm T f ≤ 1)
    (drift : Drift T h f w (E s) (Sc.eps α (Fintype.card H)))
    (abund : ThickRows T U o v h r p W S α f)
    (h1 : covers W 1) (h2 : covers W 2) (h3 : covers W 3) : False := by
  obtain ⟨_,_,_,_,_,_,ct,high⟩ :=
    high_rows input test hU support norm drift abund h1 h2
  exact heavy_false _ (density_nn _ _ _) _ W (Sc.a_pos input.alpha)
    (Nat.cast_pos.mpr (Sc.theta_pos input.alpha)) (Sc.big input.alpha) high (ct 3 h3)

#print axioms high_rows
#print axioms regular_exclusion

end ConcreteF.Row

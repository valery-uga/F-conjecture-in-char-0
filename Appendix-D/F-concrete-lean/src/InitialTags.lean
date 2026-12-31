import InitialOffer

/-!
# Selecting a disjoint family of safe finite-place tags

On any outer interval we have a concrete pair of place families.
For each eligible row take a single finite place above threshold if
there is one. A failure to find such a place is covered by three
events. The construction and the bounds for the first two are proved
here. The remaining estimate is the elimination of complex places.
-/
open scoped Classical NumberField BigOperators
open NumberField RationalSections RationalSections.Localization
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_arch sites_fin)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x : ℕ} (o : Offer T x)

def SeenAt (j : Fin 2) (v : ↥(sites o.s)) (i : T.Active) :=
  Regular.level x loss ≤ Signed.atCore T (o.y j v) i

def arch (v : InfinitePlace Ground) : ↥(sites o.s) := ⟨_,sites_arch o.s v⟩

abbrev ComplexTests := Fin 2 × InfinitePlace Ground

def complexCost : ℝ := allowance / (4 * ((Fintype.card ComplexTests:ℝ)+1))

def ComplexSmall :=
  ∀ i v, mass T.wt (fun r => childAt T x r ∧ SeenAt o i (arch o v) r) ≤ complexCost

def ComplexOnly :=
  mass T.wt (fun i => childAt T x i ∧ ∃ j v, SeenAt o j (arch o v) i) ≤ allowance/4

theorem small_total (h : ComplexSmall o) : ComplexOnly o := by
  let R := fun k : ComplexTests => fun i => childAt T x i ∧ SeenAt o k.1 (arch o k.2) i
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn R).trans ?_)
  · rintro i ⟨c,j,v,t⟩; exact ⟨(j,v),c,t⟩
  refine (Finset.sum_le_sum (fun k _ => h k.1 k.2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,complexCost,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  linarith only [allowance_pos]

def candidate (v : ↥(labels o)) (i : T.Active) :=
  ∃ j p, p.val = Sum.inr v.val ∧ SeenAt o j p i

def selected (i : T.Active) : ↥(labels o) :=
  if e : ∃ v, candidate o v i then Classical.choose e else Classical.choice (labels_nonempty o)

def tag (v : ↥(labels o)) (i : T.Active) :=
  childAt T x i ∧ i.1.val ∈ T.safeOut omegaK actionDepth ∧
    candidate o v i ∧ selected o i = v

theorem unique (i : T.Active) (v w : ↥(labels o)) (l : tag o v i) (r : tag o w i) : v = w :=
  l.2.2.2.symm.trans r.2.2.2

theorem fixed {i : T.Active} (e : ∃ v, candidate o v i) : candidate o (selected o i) i := by
  rw [selected,dif_pos e]
  exact Classical.choose_spec e

theorem finite_seen {p : PrimeOf Ground} (h : Sum.inr p ∈ sites o.s) (j : Fin 2)
    {i : T.Active} (seen : SeenAt o j ⟨_,h⟩ i) : ∃ v, candidate o v i := by
  have le := (sites_fin o.s p).mp h
  exact ⟨⟨p,mem_primeList.mpr (le.trans (E.grows _))⟩,j,⟨_,h⟩,rfl,seen⟩

theorem boundary_cost (T : Table Ground) (core : Core T) (x : ℕ) :
    mass T.wt (fun i => childAt T x i ∧ i.1.val ∉ T.safeOut omegaK actionDepth) ≤ allowance/4 := by
  have pos : 0 < actionDepth := (by decide : 0 < 2^32).trans_le depth_lower
  have h := core.boundary.anchor_out core.tests pos (childAt T x) (opSet_initial _ _)
    (fun _ hi => hi.1)
  rw [SecondChart.height_anchor] at h
  have le : (2:ℝ)^32 ≤ actionDepth := by exact_mod_cast depth_lower
  exact h.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) le).trans
    (by norm_num [allowance]))

theorem cover (core : Core T) (ex : ComplexOnly o) :
    mass T.wt (fun i => childAt T x i ∧ ¬∃ v, tag o v i) ≤ allowance := by
  have cost := mass_or T.wt_nn o.cover (mass_or T.wt_nn (boundary_cost T core x) ex)
  refine le_trans (mass_mono T.wt_nn ?_) (cost.trans (by norm_num [loss,allowance]))
  rintro i ⟨child,no⟩
  by_cases outside : i.1.val ∈ T.safeOut omegaK actionDepth
  · by_cases hit : ∃ j v, SeenAt o j v i
    · obtain ⟨j,⟨v,hv⟩,g⟩ := hit
      rcases v with c|p
      · exact .inr (.inr ⟨child,j,c,g⟩)
      have e := finite_seen o hv j g
      exact (no ⟨_,child,outside,fixed o e,rfl⟩).elim
    exact .inl ⟨child,hit⟩
  exact .inr (.inl ⟨child,outside⟩)

/-- The congruence bound and its precision are still needed. Only the
finite tags actually selected on safe rows enter this requirement. -/
structure Movement where
  atTime : ℕ
  after : clock x ≤ atTime
  before : horizon atTime ≤ out x
  n : ↥(labels o) → ℕ
  positive : ∀ v, NeZero (n v)
  depths : ∀ v, n v ≤ first atTime
  err : ↥(labels o) → ℝ
  sum : ∑ v, err v ≤ allowance
  move : ∀ v, CongruenceLaw v.val (n v) omegaK (horizon atTime)
    (Final.cut T.wt (tag o v)) T.colors (err v)

def build (core : Core T) (h : Outer x) (ex : ComplexOnly o) (mv : Movement o) : First T x where
  limits := h
  clock := mv.atTime
  enters := (enters x).trans mv.after
  exits := mv.before
  V := ↥(labels o)
  finite := inferInstance
  populated := labels_nonempty o
  p := Subtype.val
  injective := Subtype.val_injective
  n := mv.n
  positive := mv.positive
  count := (size o).trans ((jump 100000).mono mv.after)
  norms v := (heights o v).trans ((jump 100000).mono mv.after)
  depths := mv.depths
  tag := tag o
  safe _ _ e := e.2.1
  initial _ _ e := e.1
  disj := unique o
  cover := cover o core ex
  err := mv.err
  sum := mv.sum
  move := mv.move

#print axioms small_total
#print axioms boundary_cost
#print axioms unique
#print axioms cover
#print axioms build
end ConcreteF.Windows.Initial

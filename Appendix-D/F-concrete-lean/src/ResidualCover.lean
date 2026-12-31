import ResidualRule

/-!
# Good sides of one tricolored triangle

The coverage event includes every naming of the three active colors.
The same window and the same collection of test elements are used for
all sides. The support statement refers to the finite expansion in the
original group action.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree
open ConcreteF.SecondChart (Good Bdd)
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t α : ℝ} {K : Size} {A u d e r : ℕ} {I : Type}
    {T : Table Ground} {x y z : Pt Ground}

def Covered (T : Table Ground) (K : Size) (A e : ℕ) (W : T.Active → Prop)
    (m c : I → Ground) (α t : ℝ) :=
  ∃ a b : ℕ, A ≤ a ∧ E a ≤ b ∧ b ≤ e ∧ ∃ f : I → T.Point → ℝ,
    mass T.wt (fun s => W s ∧ ∀ i, f i (row T T.core s) < (α^3/2^16)/4) < α ∧
    ∀ i, FiniteVec T (f i) ∧ 0 ≤ f i ∧ (∀ p, f i p ≤ 1) ∧ rootNorm T (f i) ≤ 1 ∧
      (∀ p : T.Point, p.1 ∉ T.expand omegaK (e+7) → f i p = 0) ∧
      ∀ w ∈ extra a (K b), rootNorm T (shift T (rowOp (m i) (c i) w) (f i) - f i) ≤ 4*t

variable {p : Bundle t (levels t)}

theorem Correct.pair_minima
    (work : Correct (RowReady K {(1,0)} e) A A r p)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t)
    (small : t ≤ (α^3/2^16)/1024) (lim : e+3 ≤ d) :
    ∃ n, ∃ a : PairMinima T (p.offers n) t,
      mass T.wt (fun s => baseEvent T s ∧ ∀ i, a.b i (row T T.core s) < (α^3/2^16)/4) < α := by
  refine horizontal_selection T test expanded ha ha1 ht small _ work.tree lim (fun i => ?_)
  exact (work.spec i).rows T pairWeight pairWeight_law.nn (pairM Ground) (pairC Ground)
    (fun _ => 1) (fun _ => 0) (fun _ => Finset.mem_singleton_self _) (by simp)

theorem pair_depth (e : ℕ) (i : Fin 2) :
    RatFunc.C (pairM Ground i) ∈ opSet omegaK (e+4) ∧
    RatFunc.C (pairC Ground i) ∈ opSet omegaK (e+4) := by
  fin_cases i
  · simp only [pairM,pairC,Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,map_zero,and_self]
    exact opSet_zero _ _
  change RatFunc.C (-1 : Ground) ∈ _ ∧ RatFunc.C (1:Ground) ∈ _
  rw [map_neg,map_one]
  exact ⟨opSet_neg (opSet_one _ (e+3)),opSet_one _ _⟩

theorem horizontal_cover {Q : ℕ → Branch t → Prop} (work : Correct Q A A r p)
    (test : T.tests omegaK d) (ht : 0 < t) {n : Node (Calls t) (levels t)}
    (a : PairMinima T (p.offers n) t) (front : Front K e (p.states n) (p.offers n))
    (hit : mass T.wt (fun s => baseEvent T s ∧
      ∀ i, a.b i (row T T.core s) < (α^3/2^16)/4) < α) :
    Covered T K A e (baseEvent T) (pairM Ground) (pairC Ground) α t := by
  have center := front.center
  obtain ⟨b,wb,lim,_,use⟩ := front
  refine ⟨_,b,work.state n,wb,lim,a.b,hit,fun i => ?_⟩
  obtain ⟨pos,bd,norm,drift⟩ := horizontal_outputs test ht.le a i
  have f := a.b_finite (fun _ => finiteVec_indicator T (baseEvent T)) i
  exact ⟨f,pos,bd,norm,a.indicator_support i (pair_depth e i).1 (pair_depth e i).2
    (fun v h => opSet_mono _ (Nat.le_add_right _ _) (center v h)),fun _ h => drift _ (use h)⟩

theorem Correct.pair_cover (work : Correct (RowReady K {(1,0)} e) A A r p)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t)
    (small : t ≤ (α^3/2^16)/1024) (lim : e+3 ≤ d) :
    Covered T K A e (baseEvent T) (pairM Ground) (pairC Ground) α t := by
  obtain ⟨n,a,hit⟩ := work.pair_minima test expanded ha ha1 ht small lim
  exact horizontal_cover work test ht a (work.spec n).front hit

def trianglePairs (x y z : Pt Ground) :=
  Finset.univ.image fun i => (threeL x y z i,threeU x y z i)

theorem triangle_size (x y z : Pt Ground) : ((trianglePairs x y z).card:ℝ) ≤ 3 := by
  exact_mod_cast (show (trianglePairs x y z).card ≤ 3 from Finset.card_image_le.trans (by simp))

theorem triangle_coeff (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (big : primeP ≤ u+4) (price : scalarBound (u+4) ≤ A) :
    Nonempty (Coefficients (trianglePairs x y z) A) := by
  refine ⟨⟨u+4,big,price,?_⟩⟩
  intro b hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
  exact (threeLine_mem hx hy hz i).2.2

theorem Correct.three_cover (work : Correct (RowReady K (trianglePairs x y z) e) A A r p)
    (good : Good x y z) (test : T.tests omegaK d)
    (size : (T.expand omegaK d).card ≤ 2*T.core.card)
    (hx : Bdd omegaK e x) (hy : Bdd omegaK e y) (hz : Bdd omegaK e z)
    (lim : e+8 ≤ d) (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t)
    (small : t ≤ (α^3/2^16)/1024) :
    Covered T K A e (rowEvent T x y z) (threeM x y z) (threeC x y z) α t := by
  have arith (j) : RowArithmetic T thirdWeights (threeM x y z) (threeC x y z)
      (threeL x y z) (threeU x y z) (p.offers j) omegaK e t 3 :=
    (work.spec j).rows T thirdWeights thirdLaw.nn _ _ _ _
      (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (triangle_size x y z)
  have scalars (j) : ∀ a ∈ (p.offers j).center, RatFunc.C (a:Ground) ∈ opSet omegaK (e+4) :=
    fun a h => opSet_mono _ (Nat.le_add_right _ _) ((work.spec j).front.center a h)
  obtain ⟨n,a,hit,all⟩ := three_sides T good test size hx hy hz lim ha ha1 ht small
    _ work.tree arith scalars
  obtain ⟨b,wb,lim',_,use⟩ := (work.spec n).front
  refine ⟨_,b,work.state n,wb,lim',a.b,hit,fun i => ?_⟩
  obtain ⟨pos,bd,norm,supp,drift⟩ := all i
  have f := a.b_finite (fun _ => finiteVec_indicator T (rowEvent T x y z)) i
  exact ⟨f,pos,bd,norm,supp,fun _ h => drift _ (use h)⟩

#print axioms Correct.pair_cover
#print axioms Correct.three_cover
end ConcreteF.TriEnergy.Residual.FixedField

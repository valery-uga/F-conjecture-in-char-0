import FRMomEnergyMove
import FRMomEnergyExact

/-!
# Finite energy lower bound for three distinct slopes

The transported successful subevents have their original mass on the
expanded core. Independent samples can be collinear, but the omitted
probability is bounded by the largest atom of the intercept law. The
three normalized energies enter symmetrically.
-/
open scoped Classical BigOperators
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
open ConcreteF.SecondChart (Good offset ratio pole sec Bdd lin_mem)
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A] {x y z : Pt k}
    {w : k} {d e : ℕ} {q : A → ℝ}

theorem good_height (h : Good x y z) : H {sec x,sec y,sec z} = 1 := by
  let S := ({sec x,sec y,sec z} : Finset (RatFunc k))
  have b : height S ≤ 1 := by
    apply plane_le (o := 0) (one_ne_zero : (1 : RatFunc k) ≠ 0)
    intro t ht
    refine ⟨t,?_,by simp⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨_,_,rfl⟩
    · exact ⟨_,_,rfl⟩
    exact ⟨_,_,rfl⟩
  have hn : height S ≠ 0 := by
    intro zero
    obtain ⟨v,hv⟩ := collinear (show sec y ∈ S by simp [S]) zero
    obtain ⟨s,eq⟩ := (same_run (base_runs _ v) (hv _ (by simp [S] : sec z ∈ S))
      h.sec_ne.2.2.symm _).mp (hv _ (by simp [S] : sec x ∈ S))
    let r := (s-ratio x y z)*SecondChart.ell y z
    have E : RatFunc.C (offset x y z) = RatFunc.C r *
        (RatFunc.X - RatFunc.C (SecondChart.shift y z)) := by
      rw [h.offset_eq,eq,show r = _ from rfl,map_mul,map_sub,h.linear_side]
      ring
    have nr : RatFunc.C r ≠ 0 :=
      left_ne_zero_of_mul (E ▸ (map_ne_zero RatFunc.C).mpr h.off)
    apply variable_varies (k := k)
    refine ⟨offset x y z/r + SecondChart.shift y z,?_⟩
    rw [map_add,map_div₀,E,mul_div_cancel_left₀ _ nr,sub_add_cancel]
  change (height S : ℝ) = 1
  exact_mod_cast (show height S = 1 by omega)

variable (T : Table k)
def rowEvent (x y z : Pt k) (i : T.Active) :=
  tricolor (T.colors i (sec x)) (T.colors i (sec y)) (T.colors i (sec z))

theorem rowEvent_mass (h : Good x y z) (test : T.tests w d)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z) (lim : e+2 ≤ d) :
    mass T.wt (rowEvent T x y z) = 1 := by
  have s := T.law test {sec x,sec y,sec z}
    (Finset.insert_subset (opSet_mono w lim hx.sec_mem)
      (Finset.insert_subset (opSet_mono w lim hy.sec_mem)
        (Finset.singleton_subset_iff.mpr (opSet_mono w lim hz.sec_mem))))
  refine Eq.trans ?_ (s.trans (good_height h))
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowEvent,flag_tri,flag_seen,Finset.image_insert,Finset.image_singleton]

theorem rowEvent_norm (h : Good x y z) (test : T.tests w d)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z) (lim : e+2 ≤ d) :
    sqNorm T (indicator T (rowEvent T x y z)) = 1 :=
  (sqNorm_indicator T _).trans (rowEvent_mass T h test hx hy hz lim)

theorem three_lower (h : Good x y z) (test : T.tests w d)
    (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64)
    (u : A → k) (inj : Function.Injective u) (mem : ∀ i, RatFunc.C (u i) ∈ opSet w e)
    (lim : e+8 ≤ d) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (W : T.Active → Prop) (named : Named T W (sec x) (sec y) (sec z))
    (hw : α ≤ mass T.wt W) :
    3*(α^3/2^16) ≤
      rowEnergy T q u (sideM y z) (sideC y z) (pole x y z) (ratio x y z) (indicator T W) +
      rowEnergy T q u (sideM z x) (sideC z x) (pole y z x) (ratio y z x) (indicator T W) +
      rowEnergy T q u (sideM x y) (sideC x y) (pole z x y) (ratio z x y) (indicator T W) := by
  let U := T.expand w d
  let X (p : Pt k) (a : A) := lin p.1 (u a)
  let Z := fun (i : T.Rows U) a b c =>
    triVec T h (u a) (u b) (u c) (indicator T W) (row T U i)
  have m {v : Pt k} (hv : Bdd w e v) (a : A) : member w d (X v a) :=
    ⟨opSet_mono w (by omega) (lin_mem hv.1 (mem a)), v.1,u a,rfl⟩
  have lo := weighted_lower_three (T.W U) (T.W_nn U) pq
    (tableRead T w d (X x)) (tableRead T w d (X y)) (tableRead T w d (X z))
    Z (fun i _ a b c => triVec_nn T h _ _ _ _ _)
    (fun i _ a b c => triVec_correct T h _ _ _ named (row T U i)) ha ha1
    (fun a b c => triangle_cap T test size (m hx a) (m hy b) (m hz c))
    (fun a b c => three_cap T test size (m hx) (m hy) (m hz) a b c)
    ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 63/64)).trans
      (triVec_total T h hx hy hz lim pq atom u inj mem W))
  have h₂ := rotate_good h
  have h₃ := rotate_good h₂
  have e₂ (i) : rot (Z i) = fun b c a =>
      triVec T h₂ (u b) (u c) (u a) (indicator T W) (row T U i) := by
    funext b c a
    exact congrFun (triVec_rotate T h _ _ _ _) _
  have e₃ (i) : rot (rot (Z i)) = fun c a b =>
      triVec T h₃ (u c) (u a) (u b) (indicator T W) (row T U i) := by
    rw [e₂]
    funext c a b
    exact congrFun (triVec_rotate T h₂ _ _ _ _) _
  simp_rw [e₃,e₂] at lo
  rw [← triVec_axis T h hx hy hz lim q u mem W,
    ← triVec_axis T h₂ hy hz hx lim q u mem W,
    ← triVec_axis T h₃ hz hx hy lim q u mem W]
  exact lo

def threeM (x y z : Pt k) : Fin 3 → k := ![sideM y z,sideM z x,sideM x y]
def threeC (x y z : Pt k) : Fin 3 → k := ![sideC y z,sideC z x,sideC x y]
def threeL (x y z : Pt k) : Fin 3 → k := ![pole x y z,pole y z x,pole z x y]
def threeU (x y z : Pt k) : Fin 3 → k := ![ratio x y z,ratio y z x,ratio z x y]

theorem three_weighted (h : Good x y z) (test : T.tests w d)
    (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ 1/64)
    (u : A → k) (inj : Function.Injective u) (mem : ∀ i, RatFunc.C (u i) ∈ opSet w e)
    (lim : e+8 ≤ d) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (W : T.Active → Prop) (named : Named T W (sec x) (sec y) (sec z))
    (hw : α ≤ mass T.wt W) :
    α^3/2^16 ≤ wgt (fun _ : Fin 3 => (1:ℝ)/3)
      (fun i => rowEnergy T q u (threeM x y z i) (threeC x y z i)
        (threeL x y z i) (threeU x y z i) (indicator T W)) := by
  have lo := three_lower T h test size hx hy hz pq atom u inj mem lim ha ha1 W named hw
  rw [wgt, Fin.sum_univ_three]
  simp [threeM,threeC,threeL,threeU]
  linarith only [lo]

#print axioms good_height
#print axioms rowEvent_norm
#print axioms three_lower
#print axioms three_weighted
end ConcreteF.TriEnergy

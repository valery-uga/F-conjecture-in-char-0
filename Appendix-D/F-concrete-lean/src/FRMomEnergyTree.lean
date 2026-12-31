import FRMomEnergyThree
import VecTreeSides

/-!
# From the row estimate to the three selected dilations

A single selection of coefficients covers all but mass α of the whole
tricolored triangle. Its three components use the same scalar law. The
quantitative arithmetic premise is displayed as RowArithmetic.
-/

open scoped Classical BigOperators
open ConcreteF.Final
open ConcreteF.SecondChart (Good Bdd ratio pole ratio_mem pole_mem)
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k J N : Type*} [Field k] {x y z : Pt k} {w : k} {e d : ℕ} {t α : ℝ}

def thirdWeights (_ : Fin 3) : ℝ := 1/3

theorem thirdLaw : IsLaw thirdWeights where
  nn _ := by norm_num [thirdWeights]
  total := by norm_num [thirdWeights]

theorem threeCoefficients (h : Good x y z) (i : Fin 3) :
    threeL x y z i ≠ 0 ∧ threeL x y z i ≠ 1 ∧
    threeU x y z i = 1 - threeL x y z i := by
  have a {x y z : Pt k} (p : Good x y z) :
      pole x y z ≠ 0 ∧ pole x y z ≠ 1 ∧ ratio x y z = 1 - pole x y z :=
    ⟨p.pole_ne,p.pole_ne_one,by rw [pole,sub_sub_cancel]⟩
  fin_cases i
  · exact a h
  · exact a (rotate_good h)
  exact a (rotate_good (rotate_good h))

theorem threeLine_mem (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z)
    (i : Fin 3) :
    RatFunc.C (threeM x y z i) ∈ opSet w (e+4) ∧
    RatFunc.C (threeC x y z i) ∈ opSet w (e+4) ∧
    RatFunc.C (threeL x y z i) ∈ opSet w (e+4) ∧
    RatFunc.C (threeU x y z i) ∈ opSet w (e+4) := by
  have b {x y z : Pt k} (a₁ : Bdd w e x) (a₂ : Bdd w e y) (a₃ : Bdd w e z) :
      RatFunc.C (sideM y z) ∈ opSet w (e+4) ∧ RatFunc.C (sideC y z) ∈ opSet w (e+4) ∧
      RatFunc.C (pole x y z) ∈ opSet w (e+4) ∧ RatFunc.C (ratio x y z) ∈ opSet w (e+4) :=
    ⟨opSet_mono w (by omega) (sideM_mem a₂ a₃), sideC_mem a₂ a₃,
      opSet_mono w (by omega) (pole_mem a₁ a₂ a₃), opSet_mono w (by omega) (ratio_mem a₁ a₂ a₃)⟩
  fin_cases i
  · exact b hx hy hz
  · exact b hy hz hx
  exact b hz hx hy

theorem three_cover (T : Table k) (h : Good x y z) (test : T.tests w d)
    (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z) (lim : e+8 ≤ d)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t) (small : t ≤ (α^3/2^16)/1024)
    (offers : N → Offer kˣ J) {L : Finset kˣ} (tree : Reaches offers (levels t) L)
    (arith : ∀ n, RowArithmetic T thirdWeights (threeM x y z) (threeC x y z)
      (threeL x y z) (threeU x y z) (offers n) w e t 3) :
    ∃ n, ∃ a : Minima T (action (threeM x y z) (threeC x y z)) thirdWeights
        (fun _ => indicator T (rowEvent T x y z)) (offers n) t,
      mass T.wt (fun r => rowEvent T x y z r ∧
        ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4) < α := by
  have sz := rowEvent_mass T h test hx hy hz (by omega)
  apply row_cover T thirdLaw ha ht small (by norm_num : (0:ℝ) ≤ 3) le_rfl _ sz offers tree arith
  intro q W sub lower
  have atom (a : ↥q.support) : q.p a ≤ 1/64 :=
    (q.atom a).trans (small.trans (by linarith only [pow_le_one₀ ha.le ha1 (n := 3)]))
  exact three_weighted T h test size hx hy hz q.law atom Subtype.val
    Subtype.val_injective q.small lim ha ha1 W sub lower

theorem three_sides (T : Table k) (h : Good x y z) (test : T.tests w d)
    (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w e x) (hy : Bdd w e y) (hz : Bdd w e z) (lim : e+8 ≤ d)
    (ha : 0 < α) (ha1 : α ≤ 1) (ht : 0 < t) (small : t ≤ (α^3/2^16)/1024)
    (offers : N → Offer kˣ J) {L : Finset kˣ} (tree : Reaches offers (levels t) L)
    (arith : ∀ n, RowArithmetic T thirdWeights (threeM x y z) (threeC x y z)
      (threeL x y z) (threeU x y z) (offers n) w e t 3)
    (scalars : ∀ n, ∀ r ∈ (offers n).center, RatFunc.C (r:k) ∈ opSet w (e+4)) :
    ∃ n, ∃ a : Minima T (action (threeM x y z) (threeC x y z)) thirdWeights
        (fun _ => indicator T (rowEvent T x y z)) (offers n) t,
      mass T.wt (fun r => rowEvent T x y z r ∧
        ∀ i, a.b i (row T T.core r) < (α^3/2^16)/4) < α ∧
      ∀ i, 0 ≤ a.b i ∧ (∀ p, a.b i p ≤ 1) ∧ rootNorm T (a.b i) ≤ 1 ∧
        (∀ p : T.Point, p.1 ∉ T.expand w (e+7) → a.b i p = 0) ∧
        ∀ r ∈ (offers n).tests, rootNorm T
          (shift T (rowOp (threeM x y z i) (threeC x y z i) r) (a.b i) - a.b i) ≤ 4*t := by
  obtain ⟨n,a,cov⟩ := three_cover T h test size hx hy hz lim ha ha1 ht small offers tree arith
  refine ⟨n,a,cov,fun i => ?_⟩
  obtain ⟨b,p,r⟩ := a.indicator_bounds (rowEvent_mass T h test hx hy hz (by omega)) i
  obtain ⟨hm,hc,_⟩ := threeLine_mem hx hy hz i
  exact ⟨b,p,r,a.indicator_support i hm hc (scalars n),
    a.indicator_drift thirdLaw.nn ht.le i (by norm_num [thirdWeights])⟩

#print axioms threeCoefficients
#print axioms threeLine_mem
#print axioms three_cover
#print axioms three_sides
end ConcreteF.TriEnergy.Tree

import FRMomEnergyCore

/-!
# Both horizontal energies are close to one third

The input table tests a bounded list of degree-one labels. The norm
uses all the group positions and its comparison error is explicit.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k A : Type*} [Field k] [Fintype A]
    {q : A → ℝ} {w : k} {d e : ℕ} {ε : ℝ}

private theorem pair_error_real {s r D L : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hs : 1-ε ≤ s) (hr : r ≤ 1+ε) (hD : 0 ≤ D) (hD' : D ≤ ε^2)
    (hL : s * ((1-D)/3) ≤ L) (hU : L ≤ r * ((1-D)/3)) :
    |L - 1/3| ≤ ε := by
  have le : D ≤ ε := hD'.trans (by nlinarith)
  have l : 0 ≤ (1-D)/3 := by linarith
  have low := mul_le_mul_of_nonneg_right hs l
  have up := mul_le_mul_of_nonneg_right hr l
  rw [abs_le]
  constructor
  · nlinarith only [low,hL,h0,hD,le,mul_nonneg h0 hD]
  · nlinarith only [up,hU,h0,hD,mul_nonneg h0 hD]

/-- The comparison theorem applies in either order of the two samples. -/
theorem pair_error (T : Table k) (test : T.tests w d)
    (bd : T.Boundary w d) (ex : d*(T.expand w d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ ε) (ep : ε ≤ 1)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ ε) (x : A → k) (inj : Function.Injective x)
    (hx : ∀ a, RatFunc.C (x a) ∈ opSet w d)
    (F : A → A → T.Point → ℝ)
    (supp : ∀ a b i, i.1 ∉ T.expand w d → F a b i = 0)
    (pos : ∀ a b i, 0 ≤ F a b i)
    (up : ∀ a b i, F a b i ≤ fullPair (T.read i) (x a) (x b))
    (safe : ∀ a b i, i.1 ∈ T.safeIn w d → F a b i = fullPair (T.read i) (x a) (x b)) :
    |(wgt q fun a => sqNorm T (mix T q (F a))) - 1/3| ≤ ε := by
  rw [← axis2_weight T q (T.expand w d) F supp]
  have h := core_average T test pq x inj hx F pos up safe
  have hε : 0 ≤ ε := le_trans (by positivity) sm
  exact pair_error_real hε ep
    ((sub_le_sub_left sm 1).trans (safeIn_fraction T bd hd))
    ((expand_fraction T ex hd).trans (add_le_add_right sm _))
    (cube_error pq atom).1 (cube_error pq atom).2 h.1 h.2

/-- The pair hypothesis for each of the two horizontal sides. -/
theorem horizontal_third (T : Table k) (test : T.tests w d)
    (bd : T.Boundary w d) (ex : d*(T.expand w d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ ε) (ep : ε ≤ 1)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ ε) (x : A → k) (inj : Function.Injective x)
    (hx : ∀ a, RatFunc.C (x a) ∈ opSet w e) (lim : e+3 ≤ d) :
    |pairEnergy T q x 0 0 (indicator T (baseEvent T)) - 1/3| ≤ ε ∧
    |pairEnergy T q x (-1) 1 (indicator T (baseEvent T)) - 1/3| ≤ ε := by
  have mem (a : A) := opSet_mono w (show e ≤ d by omega) (hx a)
  have b := pair_error T test bd ex hd sm ep pq atom x inj mem
  let F (a b : A) := pairVec T (x a) (x b) (indicator T (baseEvent T))
  have supp (a b : A) : ∀ i, i.1 ∉ T.expand w d → F a b i = 0 :=
    pairVec_support T _ (hx a) (hx b) lim
  have up (a b : A) (i : T.Point) : F a b i ≤ fullPair (T.read i) (x a) (x b) :=
    pairVec_active T (baseEvent_named T) _ _ _
  have safe (a b : A) (i : T.Point) (hi : i.1 ∈ T.safeIn w d) :
      F a b i = fullPair (T.read i) (x a) (x b) :=
    pairVec_safe T i hi (hx a) (hx b) lim
  obtain ⟨p,t⟩ := pairVec_energy T q x (indicator T (baseEvent T))
  rw [← p, ← t]
  refine ⟨b F supp (fun _ _ _ => pairVec_nn _ _ _ _ _) up safe,
    b (fun a b => F b a) (fun a b => supp b a) (fun _ _ _ => pairVec_nn _ _ _ _ _) ?_ ?_⟩
  · exact fun a b i => (up b a i).trans_eq (fullPair_sym _ _ _)
  exact fun a b i hi => (safe b a i hi).trans (fullPair_sym _ _ _)

/-- The same comparison on the equally weighted direct sum. -/
theorem horizontal_third_weighted (T : Table k) (test : T.tests w d)
    (bd : T.Boundary w d) (ex : d*(T.expand w d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ ε) (ep : ε ≤ 1)
    (pq : IsLaw q) (atom : ∀ a, q a ≤ ε) (x : A → k) (inj : Function.Injective x)
    (hx : ∀ a, RatFunc.C (x a) ∈ opSet w e) (lim : e+3 ≤ d) :
    |wgt (fun _ : Fin 2 => (1:ℝ)/2)
       (fun i => rowEnergy T q x (pairM k i) (pairC k i) 1 0 (indicator T (baseEvent T))) -
       1/3| ≤ ε := by
  obtain ⟨h1,h2⟩ := horizontal_third T test bd ex hd sm ep pq atom x inj hx lim
  rw [wgt,Fin.sum_univ_two]
  simp only [pairM,pairC,Matrix.cons_val_zero,Matrix.cons_val_one,← pairEnergy_eq T pq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h2.1,h1.2,h2.2]

#print axioms horizontal_third
#print axioms horizontal_third_weighted

end ConcreteF.TriEnergy

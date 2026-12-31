import SpectralGap
import VecTreePair
import SignedCutFromPair

/-!
# Two horizontal components with one energy gap

The weight of either component is 1/2. Both energy differences are
nonnegative, so one comparison at tolerance 158t gives squared
remainder at most 1422t for each component, before any cut is chosen.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G A S : Type*} [Field k] [CommGroup G] [Fintype A] [Fintype S]
    (T : Table k) (D : G →* Posn k) {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v))
    (x : S → A → G) (v₀ : S) {f : T.Point → ℝ} {t : ℝ}

include hq in
theorem pair_output (hf : FiniteVec T f) (f0 : 0 ≤ f) (f1 : rootNorm T f ≤ 1)
    (gap : Qsame T D q x f - Qind T D q x f ≤ 316*t) :
    PairOutput T f (fun v => applyOp T D (B q x v₀ v) f) t := by
  refine ⟨hf,f0,f1,(fun v => apply_finite _ _ _ hf),?_,?_,?_⟩
  · exact (remainder_bound T D hq x v₀ hf).trans (by linarith only [gap])
  · refine (B_sum_sq T D hq x v₀ hf).trans ?_
    rw [← rootNorm_sq]
    exact pow_le_one₀ (rootNorm_nn _ _) f1
  intro C
  rw [← apply_Bcut]
  exact (Bcut_contract T D hq x v₀ C hf).trans f1

include hq in
theorem paired (D : Fin 2 → G →* Posn k) (b : Fin 2 → T.Point → ℝ)
    (hb : ∀ i, FiniteVec T (b i)) (b0 : ∀ i, 0 ≤ b i) (b1 : ∀ i, rootNorm T (b i) ≤ 1)
    (gap : |wgt pairWeight (fun i => Qsame T (D i) q x (b i)) -
          wgt pairWeight (fun i => Qind T (D i) q x (b i))| ≤ 158*t)
    (i : Fin 2) :
    PairOutput T (b i) (fun v => applyOp T (D i) (B q x v₀ v) (b i)) t := by
  apply pair_output T _ hq x v₀ (hb i) (b0 i) (b1 i)
  have h := (abs_le.mp gap).2
  simp only [wgt,Fin.sum_univ_two,pairWeight] at h
  fin_cases i
  · exact (show Qsame T (D 0) q x (b 0) - Qind T (D 0) q x (b 0) ≤ 316*t by
      linarith only [h,gap_nonnegative T (D 1) hq x v₀ (hb 1)])
  exact (show Qsame T (D 1) q x (b 1) - Qind T (D 1) q x (b 1) ≤ 316*t by
    linarith only [h,gap_nonnegative T (D 0) hq x v₀ (hb 0)])

variable {J : Type*} {o : Offer kˣ J} {w : k} {d : ℕ}

theorem minima_pair_output {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v))
    (x : S → A → kˣ) (v₀ : S) (test : T.tests w d)
    (ht : 0 ≤ t) (a : PairMinima T o t)
    (gap : |wgt pairWeight (fun i => Qsame T (action (pairM k) (pairC k) i) q x (a.b i)) -
          wgt pairWeight (fun i => Qind T (action (pairM k) (pairC k) i) q x (a.b i))| ≤ 158*t)
    (i : Fin 2) :
    PairOutput T (a.b i)
      (fun v => applyOp T (action (pairM k) (pairC k) i) (B q x v₀ v) (a.b i)) t :=
  paired T hq x v₀ (action (pairM k) (pairC k)) a.b
    (a.b_finite (fun _ => finiteVec_indicator T (baseEvent T)))
    (fun j => (horizontal_outputs test ht a j).1)
    (fun j => (horizontal_outputs test ht a j).2.2.1) gap i

/-- This form spells out the precise coupling estimates required by the
comparison. The arithmetic hypotheses concern the tested laws for each
draw; no estimate on Qsame or Qind is assumed as a separate gap. -/
theorem output_of_couplings {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v))
    (x : S → A → kˣ) (v₀ : S) (test : T.tests w d)
    (bd : T.Boundary w d) (ex : d*(T.expand w d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) {e : ℕ} (lim : e+3 ≤ d)
    (ht : 0 < t) (small : t ≤ 1/1024)
    (a : PairMinima T o t) {P₁ P₂ : ScalarLaw w e t → Prop}
    (arith₁ : PairExperiment T o P₁) (arith₂ : PairExperiment T o P₂)
    (couple₁ : ∀ r : ScalarLaw w e t, P₁ r → |pairTest T r a.b -
      wgt pairWeight (fun i => Qsame T (action (pairM k) (pairC k) i) q x (a.b i))| ≤ 12*t)
    (couple₂ : ∀ r : ScalarLaw w e t, P₂ r → |pairTest T r a.b -
      wgt pairWeight (fun i => Qind T (action (pairM k) (pairC k) i) q x (a.b i))| ≤ 12*t)
    (i : Fin 2) :
    PairOutput T (a.b i)
      (fun v => applyOp T (action (pairM k) (pairC k) i) (B q x v₀ v) (a.b i)) t :=
  minima_pair_output T hq x v₀ test ht.le a
    (horizontal_gap test bd ex hd sm lim ht small a arith₁ arith₂ couple₁ couple₂) i

#print axioms pair_output
#print axioms paired
#print axioms minima_pair_output
#print axioms output_of_couplings
end ConcreteF.TriEnergy.Spectral

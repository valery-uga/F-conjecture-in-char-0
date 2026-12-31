import FluctuationDepth
import ObserveRules

/-! Extend the row depth calculation to a list with an arbitrary finite
index type, so the digit law used in Note P needs no reindexing. -/
open scoped BigOperators Classical
open ConcreteF.Final
open RationalSections.FourShifts
open ExplicitCurve (P)
open Finset Function
noncomputable section
namespace ConcreteF.Fluct.MatrixDepth

variable {K I : Type*} [Field K] [Fintype I] {w : K} {J : Type*} {u : J → K}
    {r : I → K} {N d : ℕ}

private theorem raise {x : RatFunc K} {m : ℕ} (a : x ∈ opSet w m) (h : m ≤ d) :
    x ∈ opSet w d := opSet_mono _ h a

private theorem coeff_small (r a b c : K) (t : Triple K)
    (h : RatFunc.C r ∈ opSet w d)
    (ha : RatFunc.C a ∈ opSet w d)
    (hb : RatFunc.C b ∈ opSet w d)
    (hc : RatFunc.C c ∈ opSet w d)
    (hx : RatFunc.C t.1 ∈ opSet w d)
    (hy : RatFunc.C t.2.1 ∈ opSet w d)
    (hz : RatFunc.C t.2.2 ∈ opSet w d) :
    RatFunc.C (coeff r a b c t) ∈ opSet w (d+9) := by
  simp only [coeff,bary,sq,map_sub,map_add,map_neg,map_mul,map_div₀]
  have i := opSet_div (opSet_sub hz hy) (raise h (Nat.le_succ d))
  have j := opSet_sub (opSet_add hx hy) (raise hz (Nat.le_succ d))
  have l := opSet_mul (opSet_neg h) (raise hy (Nat.le_succ d))
  have t := opSet_mul (raise (opSet_add hb hc) (Nat.le_succ _)) j
  have u := opSet_mul (raise (opSet_mul hb hc) (Nat.le_succ _)) i
  have y := opSet_add (opSet_sub (raise l (Nat.le_succ _)) t) (raise u (Nat.le_succ _))
  have z := opSet_mul (opSet_sub ha hb) (opSet_sub ha hc)
  have bnd := opSet_div y (raise z (by omega))
  have num := opSet_mul (raise (opSet_mul ha ha) (by omega : d+1 ≤ d+6)) bnd
  exact raise (opSet_div num (raise (opSet_sub ha h) (by omega))) (by omega)

def tripleValues (u : J → K) (j : Triple J) : Triple K := (u j.1,u j.2.1,u j.2.2)

omit [Fintype I] in
private theorem req_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x, RatFunc.C (u x) ∈ opSet w d)
    (i : I) (t : Request I (Triple J)) :
    RatFunc.C (requests r (tripleValues u) i t) ∈ opSet w (d+9) := by
  have box (j : Triple J) : Small3 w d (tripleValues u j) :=
    ⟨hD _,hD _,hD _⟩
  have h (a b c e : I) (j : Triple J) :=
    coeff_small _ _ _ _ _ (hr a) (hr b) (hr c) (hr e)
      (box j).1 (box j).2.1 (box j).2.2
  dsimp only [requests]
  split_ifs <;> first | exact h _ _ _ _ _ | rw [map_zero]; exact opSet_zero _ _

variable [Fintype J]

private theorem digit_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x, RatFunc.C (u x) ∈ opSet w d) (hN : N ≤ d)
    (i : I) (s : Digit I (Triple J) N) :
    RatFunc.C (digitSum (requests r (tripleValues u) i) s) ∈
      opSet w (d+10+Fintype.card (Request I (Triple J))) := by
  unfold digitSum
  rw [map_sum,← Finset.card_univ]
  apply CRT.sum_depth
  intro j _
  rw [nsmul_eq_mul,map_mul,map_natCast]
  exact opSet_mul (raise (CRT.nat_depth w _) ((s j).isLt.le.trans
    (hN.trans (by omega)))) (req_small hr hD i j)

private theorem term_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x, RatFunc.C (u x) ∈ opSet w d) (hN : N ≤ d)
    (i : I) (s : Digit I (Triple J) N) :
    Small4 w (d+10+Fintype.card (Request I (Triple J))+1)
      (digitSum (requests r (tripleValues u) i) s • axis (r i)) := by
  have ht := digit_small hr hD hN i s
  have hri := hr i
  simp only [Small4,Small3,axis,Prod.smul_mk,smul_eq_mul,map_mul,map_neg,map_one,map_div₀,sq]
  have l := opSet_div (opSet_neg (opSet_one w d)) (opSet_mul hri hri)
  have f := opSet_div (opSet_one w d) hri
  exact ⟨opSet_mul ht (opSet_one _ _), opSet_mul ht (raise l (by omega)),
    opSet_mul ht (raise (opSet_neg hri) (by omega)), opSet_mul ht (raise f (by omega))⟩

def quadSize (d : ℕ) (I : Type*) [Fintype I] (J : Type*) [Fintype J] :=
  d+10+Fintype.card (Request I (Triple J))+1+Fintype.card I

theorem delta_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x, RatFunc.C (u x) ∈ opSet w d) (hN : N ≤ d)
    (s : Draw I J N) : Small4 w (quadSize d I J) (offset r (fun i => digitSum (requests r (tripleValues u) i) (s i))) := by
  let v := fun i => digitSum (requests r (tripleValues u) i) (s i) • axis (r i)
  have h (i : I) := term_small hr hD hN i (s i)
  change Small4 w _ (∑ i, v i)
  simp only [Small4,Small3,Prod.fst_sum,Prod.snd_sum,map_sum,quadSize]
  have g (f : I → K) (hf : ∀ i, RatFunc.C (f i) ∈
      opSet w (d+10+Fintype.card (Request I (Triple J))+1)) :
      (∑ i, RatFunc.C (f i)) ∈
        opSet w (d+10+Fintype.card (Request I (Triple J))+1+Fintype.card I) := by
    rw [← Finset.card_univ]
    exact CRT.sum_depth _ _ _ _ (fun i _ => hf i)
  exact ⟨g (fun i => (v i).1) (fun i => (h i).1),
    g (fun i => (v i).2.1) (fun i => (h i).2.1),
    g (fun i => (v i).2.2.1) (fun i => (h i).2.2.1),
    g (fun i => (v i).2.2.2) (fun i => (h i).2.2.2)⟩

#print axioms delta_small
end ConcreteF.Fluct.MatrixDepth

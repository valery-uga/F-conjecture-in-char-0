import FluctuationRows
import CRTSmall
import Growth

/-!
# Arithmetic depth of all finite fluctuation requests

The input bound d includes the length N of each digit, the number of
nonzero rows, and the depth of each constant from the offset list.
The cardinality of that list is controlled by depth alone.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open ExplicitCurve (P)
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

variable {K I : Type*} [Field K] [Fintype I] {w : K} {D : Finset K}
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

def Small3 (w : K) (d : ℕ) (t : Triple K) :=
  RatFunc.C t.1 ∈ opSet w d ∧ RatFunc.C t.2.1 ∈ opSet w d ∧ RatFunc.C t.2.2 ∈ opSet w d

def Small4 (w : K) (d : ℕ) (t : Quad K) :=
  RatFunc.C t.1 ∈ opSet w d ∧ Small3 w d t.2

omit [Fintype I] in
private theorem req_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d)
    (i : I) (t : Request I (Box3 D)) :
    RatFunc.C (requests r (boxShift D) i t) ∈ opSet w (d+9) := by
  have box (j : Box3 D) : Small3 w d (boxShift D j) :=
    ⟨hD _ j.1.property,hD _ j.2.1.property,hD _ j.2.2.property⟩
  have h (a b c e : I) (j : Box3 D) :=
    coeff_small _ _ _ _ _ (hr a) (hr b) (hr c) (hr e)
      (box j).1 (box j).2.1 (box j).2.2
  dsimp only [requests]
  split_ifs <;> first | exact h _ _ _ _ _ | rw [map_zero]; exact opSet_zero _ _

private theorem digit_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d) (hN : N ≤ d)
    (i : I) (s : Digit I (Box3 D) N) :
    RatFunc.C (digitSum (requests r (boxShift D) i) s) ∈
      opSet w (d+10+Fintype.card (Request I (Box3 D))) := by
  unfold digitSum
  rw [map_sum,← Finset.card_univ]
  apply CRT.sum_depth
  intro j _
  rw [nsmul_eq_mul,map_mul,map_natCast]
  exact opSet_mul (raise (CRT.nat_depth w _) ((s j).isLt.le.trans
    (hN.trans (by omega)))) (req_small hr hD i j)

private theorem term_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d) (hN : N ≤ d)
    (i : I) (s : Digit I (Box3 D) N) :
    Small4 w (d+10+Fintype.card (Request I (Box3 D))+1)
      (digitSum (requests r (boxShift D) i) s • axis (r i)) := by
  have ht := digit_small hr hD hN i s
  have hri := hr i
  simp only [Small4,Small3,axis,Prod.smul_mk,smul_eq_mul,map_mul,map_neg,map_one,map_div₀,sq]
  have l := opSet_div (opSet_neg (opSet_one w d)) (opSet_mul hri hri)
  have f := opSet_div (opSet_one w d) hri
  exact ⟨opSet_mul ht (opSet_one _ _), opSet_mul ht (raise l (by omega)),
    opSet_mul ht (raise (opSet_neg hri) (by omega)), opSet_mul ht (raise f (by omega))⟩

def quadSize (d : ℕ) (I : Type*) [Fintype I] (D : Finset K) :=
  d+10+Fintype.card (Request I (Box3 D))+1+Fintype.card I

theorem delta_small (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d) (hN : N ≤ d)
    (s : RowSample I D N) : Small4 w (quadSize d I D) (rowDelta r D s) := by
  let v := fun i => digitSum (requests r (boxShift D) i) (s i) • axis (r i)
  have h (i : I) := term_small hr hD hN i (s i)
  change Small4 w _ (∑ i, v i)
  simp only [Small4,Small3,Prod.fst_sum,Prod.snd_sum,map_sum,quadSize]
  have g (f : I → K) (hf : ∀ i, RatFunc.C (f i) ∈
      opSet w (d+10+Fintype.card (Request I (Box3 D))+1)) :
      (∑ i, RatFunc.C (f i)) ∈
        opSet w (d+10+Fintype.card (Request I (Box3 D))+1+Fintype.card I) := by
    rw [← Finset.card_univ]
    exact CRT.sum_depth _ _ _ _ (fun i _ => hf i)
  exact ⟨g (fun i => (v i).1) (fun i => (h i).1),
    g (fun i => (v i).2.1) (fun i => (h i).2.1),
    g (fun i => (v i).2.2.1) (fun i => (h i).2.2.1),
    g (fun i => (v i).2.2.2) (fun i => (h i).2.2.2)⟩

theorem quadSize_cost (hd : 100 ≤ d) (hi : Fintype.card I ≤ d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d) : quadSize d I D + 15 ≤ P d := by
  have hd' : D.card ≤ (opSet w d).card := by
    rw [← Finset.card_image_of_injective D RatFunc.C_injective]
    exact card_le_card (image_subset_iff.mpr hD)
  let a := 2^(2^(2+2*d))
  have he : D.card ≤ a := hd'.trans (opSet_card _ _)
  have ha : d ≤ a := (show d ≤ 2+2*d by omega).trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have hc : Fintype.card (Request I (Box3 D)) ≤ a ^ 7 := by
    simp only [Request, Box3, Fintype.card_prod, Fintype.card_coe]
    calc
      _ ≤ a*(a*(a*(a*(a*(a*a))))) := by gcongr <;> exact hi.trans ha
      _ = _ := by ring
  have hp := Nat.le_self_pow (by decide : 7 ≠ 0) a
  have h8 : quadSize d I D + 15 ≤ a^8 := by
    have e := Nat.mul_le_mul_right (a^7) (show 100 ≤ a by omega)
    rw [pow_succ a 7, Nat.mul_comm (a^7),quadSize]
    omega
  have hn : 2+2*d+3 ≤ d^20 := by
    have h2 := Nat.mul_le_mul_right d hd
    rw [← sq] at h2
    exact (show 2+2*d+3 ≤ d^2 by omega).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ ≤ a^8 := h8
    _ = 2^(2^(2+2*d+3)) := by
      rw [pow_add (2:ℕ) (2+2*d) 3,pow_mul]
      rfl
    _ ≤ P d := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (hn.trans Nat.lt_two_pow_self.le))


theorem labels_small {u : K} {t : Quad K} (hu : RatFunc.C u ∈ opSet w d)
    (ht : Small4 w d t) : Small3 w (d+5) (labels u t) := by
  obtain ⟨a,b,c,e⟩ := ht
  have x := opSet_add (raise a (by omega : d ≤ d+2))
    (opSet_mul (opSet_mul hu hu) (raise b (Nat.le_succ _)))
  have y := opSet_div c hu
  have z := opSet_add x (raise y (by omega))
  simp only [Small3,labels,sq,map_add,map_mul,map_div₀]
  exact ⟨raise x (by omega),raise (opSet_add (raise a (Nat.le_succ _)) y) (by omega),
    opSet_add z (raise (opSet_mul hu e) (by omega))⟩

theorem rowPerturb_small (hd : 100 ≤ d) (hi : Fintype.card I ≤ d)
    (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d) (hN : N ≤ d)
    (s : RowSample I D N) (i : I) : Small3 w (P d) (rowPerturb r D s i) := by
  have h : d ≤ quadSize d I D := by unfold quadSize; omega
  have hn : quadSize d I D + 5 ≤ P d := by have := quadSize_cost hd hi hD; omega
  obtain ⟨a,b,c⟩ := labels_small (raise (hr i) h) (delta_small hr hD hN s)
  exact ⟨raise a hn,raise b hn,raise c hn⟩

theorem extra_small {o h v : RatFunc K} {t : Quad K}
    (ho : o ∈ opSet w d) (hh : h ∈ opSet w d) (hv : v ∈ opSet w d)
    (ht : Small4 w d t) :
    ((rowQuartet o h v).perturb t).extra ∈ opSet w (d+5) := by
  obtain ⟨a,b,c,e⟩ := ht
  have y := opSet_add (raise ho (Nat.le_succ _)) (opSet_mul a hh)
  have m := opSet_add (raise hv (Nat.le_succ _)) (opSet_mul e hh)
  have z := opSet_mul (opSet_mul b hh) (opSet_mul c hh)
  simp only [Quartet.extra,Quartet.perturb,rowQuartet,common,zero_add]
  exact raise (opSet_sub (raise y (Nat.le_succ _)) (opSet_div z m)) (by omega)

theorem row_covered (hd : 100 ≤ d) (hi : Fintype.card I ≤ d)
    (hr : ∀ i, RatFunc.C (r i) ∈ opSet w d)
    (hD : ∀ x ∈ D, RatFunc.C x ∈ opSet w d) (hN : N ≤ d)
    {o h v : RatFunc K} (ho : o ∈ opSet w d) (hh : h ∈ opSet w d) (hv : v ∈ opSet w d)
    (s : RowSample I D N) :
    ((rowQuartet o h v).perturb (rowDelta r D s)).covered (opSet w (P d)) r := by
  let n := quadSize d I D
  have lo : d ≤ n := by unfold n quadSize; omega
  have hn : n+15 ≤ P d := quadSize_cost hd hi hD
  have δ := delta_small hr hD hN s
  refine ⟨raise (extra_small (raise ho lo) (raise hh lo) (raise hv lo) δ)
    (by omega),fun i => ?_⟩
  rw [row_entries]
  obtain ⟨a,b,c⟩ := labels_small (raise (hr i) lo) δ
  have u : d ≤ n+5 := by omega
  have u' : d ≤ n+6 := by omega
  have k : n+7 ≤ P d := by omega
  have b0 := opSet_add (raise ho (Nat.le_succ _)) (opSet_mul (hr i) hv)
  exact ⟨raise (opSet_add (raise ho u') (opSet_mul a (raise hh u))) k,
    raise (opSet_add (raise ho u') (opSet_mul b (raise hh u))) k,
    raise (opSet_add (raise b0 (by omega : d+2 ≤ n+6)) (opSet_mul c (raise hh u))) k⟩

#print axioms rowPerturb_small
#print axioms row_covered
end ConcreteF.Fluct

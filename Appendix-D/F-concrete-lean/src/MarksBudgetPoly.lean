import MarksBudgetSpan
import MarksBounds

/-!
# Arithmetic depth and bounded polynomial pairs

Small w D d n P means that P has degree at most d and all its
coefficients have integral w-coordinates bounded by n. A rational
function is represented by a pair of polynomials, with no gcd step.
-/

open scoped Classical Polynomial
open Polynomial
open RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.Budget

variable {K : Type*} [Field K] {w : K} {D t n m d e : ℕ}
variable {P Q : K[X]}

structure Small (w : K) (D d n : ℕ) (P : K[X]) : Prop where
  degree : P.natDegree ≤ d
  coeff : ∀ j, Span w D n (P.coeff j)

theorem Small.mono (hp : Small w D d n P) (hd : d ≤ e) (hn : n ≤ m) :
    Small w D e m P :=
  ⟨hp.degree.trans hd,fun j => (hp.coeff j).mono hn⟩

theorem Small.bound (hp : Small w D d n P) (hd : d ≤ t) (hn : n ≤ t) :
    CoeffBound w D t P := by
  have g := hp.mono hd hn
  exact ⟨g.degree,fun j => g.coeff j.val⟩

theorem Small.zero : Small w D d n 0 :=
  ⟨by simp, fun j => by rw [coeff_zero]; exact Span.zero⟩

theorem Small.one (r : Reduction w D) (hn : 1 ≤ n) : Small w D d n 1 := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_one]
  split
  · exact (Span.one r.large.le).mono hn
  · exact Span.zero

theorem Small.C (r : Reduction w D) (hn : 1 ≤ n) :
    Small w D d n (Polynomial.C w) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split
  · exact (Span.gen r.large).mono hn
  · exact Span.zero

theorem Small.X (r : Reduction w D) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Small w D d n Polynomial.X := by
  refine ⟨by simpa using hd, fun j => ?_⟩
  rw [coeff_X]
  split
  · exact (Span.one r.large.le).mono hn
  · exact Span.zero

theorem Small.add (hp : Small w D d n P) (hq : Small w D d m Q) :
    Small w D d (n+m) (P+Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.degree hq.degree), fun j => ?_⟩
  rw [coeff_add]
  exact (hp.coeff j).add (hq.coeff j)

theorem Small.sub (hp : Small w D d n P) (hq : Small w D d m Q) :
    Small w D d (n+m) (P-Q) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.degree hq.degree), fun j => ?_⟩
  rw [coeff_sub]
  exact (hp.coeff j).sub (hq.coeff j)

theorem Small.mul (hp : Small w D d n P) (hq : Small w D e m Q)
    (r : Reduction w D) :
    Small w D (d+e) ((d+e+1)*(multiplier D*n*m)) (P*Q) := by
  have hdeg : (P*Q).natDegree ≤ d+e :=
    natDegree_mul_le.trans (Nat.add_le_add hp.degree hq.degree)
  refine ⟨hdeg,fun j => ?_⟩
  by_cases h : j ≤ d+e
  · rw [coeff_mul]
    apply (Span.sum (Finset.antidiagonal j)
      (fun t => P.coeff t.1 * Q.coeff t.2)
      (fun t _ => (hp.coeff t.1).mul (hq.coeff t.2) r)).mono
    rw [Finset.Nat.card_antidiagonal]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Span.zero

structure Scale (w : K) (D t : ℕ) : Prop where
  reduction : Reduction w D
  room : multiplier D ≤ t
  large : 6 ≤ t

theorem Scale.degree (s : Scale w D t) : t+t ≤ t^8 := by
  have := s.large
  calc
    _ = 2*t := by omega
    _ ≤ t*t := Nat.mul_le_mul_right _ (by omega)
    _ = t^2 := (sq t).symm
    _ ≤ t^8 := Nat.pow_le_pow_right (by omega) (by decide)

theorem Scale.height (s : Scale w D t) : 3*t^4+3*t^4 ≤ t^8 := by
  calc
    _ = 6*t^4 := by omega
    _ ≤ t^4*t^4 := Nat.mul_le_mul_right _
      (s.large.trans (Nat.le_self_pow (by decide) _))
    _ = t^8 := by ring

theorem Small.cross (hp : Small w D t t P) (hq : Small w D t t Q)
    (s : Scale w D t) :
    Small w D (t+t) (3*t^4) (P*Q) := by
  apply (hp.mul hq s.reduction).mono le_rfl
  have := s.large
  calc
    _ ≤ 3*t * (t*t*t) := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.room))
    _ = 3*t^4 := by ring

theorem Small.expand (hp : Small w D (t+t) (3*t^4) P) (s : Scale w D t) :
    Small w D (t^8) (t^8) P :=
  hp.mono s.degree ((Nat.le_add_right _ _).trans s.height)

theorem Small.cross_add (hp : Small w D (t+t) (3*t^4) P)
    (hq : Small w D (t+t) (3*t^4) Q) (s : Scale w D t) :
    Small w D (t^8) (t^8) (P+Q) :=
  (hp.add hq).mono s.degree s.height

theorem Small.cross_sub (hp : Small w D (t+t) (3*t^4) P)
    (hq : Small w D (t+t) (3*t^4) Q) (s : Scale w D t) :
    Small w D (t^8) (t^8) (P-Q) :=
  (hp.sub hq).mono s.degree s.height

/-- One simultaneous product. The number of factors is at most t.
Each new factor costs at most t^5 in the coefficient bound. -/
theorem Small.prod {I : Type*} {s : Finset I} {f : I → K[X]} (sc : Scale w D t)
    (hs : s.card ≤ t) (h : ∀ i ∈ s, Small w D t t (f i)) :
    Small w D (s.card * t) ((t^5)^s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact Small.one sc.reduction le_rfl
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs ⊢
    rw [Finset.prod_insert hi,pow_succ',Nat.add_mul,one_mul,Nat.add_comm (s.card*t)]
    have hip := h _ (Finset.mem_insert_self _ _)
    have hsp := ih (by omega) (fun j hj => h _ (Finset.mem_insert_of_mem hj))
    apply (hip.mul hsp sc.reduction).mono le_rfl
    have base := sc.large
    have ht : 0 < t := by omega
    have b1 : t + s.card*t + 1 ≤ 2*t^2 := by
      have hh := Nat.mul_le_mul_right t hs
      rw [Nat.add_mul, one_mul] at hh
      have pos := Nat.mul_pos ht ht
      rw [sq]
      omega
    calc
      _ ≤ 2*t^2 * (t*t*(t^5)^s.card) :=
        Nat.mul_le_mul b1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sc.room))
      _ = 2 * (t^4*(t^5)^s.card) := by ring
      _ ≤ t * (t^4*(t^5)^s.card) := Nat.mul_le_mul_right _ (by omega)
      _ = t^5*(t^5)^s.card := by ring

def Pair (w : K) (D t : ℕ) (x : RatFunc K) : Prop :=
  ∃ A B : K[X], Small w D t t A ∧ Small w D t t B ∧ B ≠ 0 ∧
    liftP K A = liftP K B * x

variable {x y : RatFunc K}

theorem Pair.mono (hx : Pair w D t x) (ht : t ≤ n) : Pair w D n x := by
  obtain ⟨A,B,hA,hB,hb,e⟩ := hx
  exact ⟨A,B,hA.mono ht ht,hB.mono ht ht,hb,e⟩

theorem Pair.ofPoly (sc : Scale w D t) (hx : Small w D t t P)
    (he : liftP K P = x) : Pair w D t x := by
  have := sc.large
  exact ⟨P,1,hx,Small.one sc.reduction (by omega),one_ne_zero,
    by rw [he,map_one,one_mul]⟩

theorem Pair.initial (sc : Scale w D t) (hx : x ∈ opSet w 0) : Pair w D t x := by
  have h : 1 ≤ t := (show 1 ≤ 6 by decide).trans sc.large
  simp only [opSet,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Pair.ofPoly sc Small.zero (map_zero _)
  · exact Pair.ofPoly sc (Small.one sc.reduction h) (map_one _)
  · exact Pair.ofPoly sc (Small.X sc.reduction h h) RatFunc.algebraMap_X
  · exact Pair.ofPoly sc (Small.C sc.reduction h) (RatFunc.algebraMap_C _)

theorem Pair.add (hx : Pair w D t x) (hy : Pair w D t y) (sc : Scale w D t) :
    Pair w D (t^8) (x+y) := by
  obtain ⟨A,B,hA,hB,hb,ex⟩ := hx
  obtain ⟨C,E,hC,hE,he,ey⟩ := hy
  refine ⟨A*E+B*C,B*E, (hA.cross hE sc).cross_add (hB.cross hC sc) sc,
    (hB.cross hE sc).expand sc,mul_ne_zero hb he,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,ex,ey]
  ring

theorem Pair.sub (hx : Pair w D t x) (hy : Pair w D t y) (sc : Scale w D t) :
    Pair w D (t^8) (x-y) := by
  obtain ⟨A,B,hA,hB,hb,ex⟩ := hx
  obtain ⟨C,E,hC,hE,he,ey⟩ := hy
  refine ⟨A*E-B*C,B*E, (hA.cross hE sc).cross_sub (hB.cross hC sc) sc,
    (hB.cross hE sc).expand sc,mul_ne_zero hb he,?_⟩
  rw [map_sub,map_mul,map_mul,map_mul,ex,ey]
  ring

theorem Pair.mul (hx : Pair w D t x) (hy : Pair w D t y) (sc : Scale w D t) :
    Pair w D (t^8) (x*y) := by
  obtain ⟨A,B,hA,hB,hb,ex⟩ := hx
  obtain ⟨C,E,hC,hE,he,ey⟩ := hy
  refine ⟨A*C,B*E,(hA.cross hC sc).expand sc,(hB.cross hE sc).expand sc,
    mul_ne_zero hb he,?_⟩
  rw [map_mul,map_mul,ex,ey]
  ring

theorem Pair.div (hx : Pair w D t x) (hy : Pair w D t y) (sc : Scale w D t) :
    Pair w D (t^8) (x/y) := by
  by_cases hz : y = 0
  · rw [hz,div_zero]
    exact (Pair.initial sc (opSet_zero _ 0)).mono (Nat.le_self_pow (by decide) _)
  obtain ⟨A,B,hA,hB,hb,ex⟩ := hx
  obtain ⟨C,E,hC,hE,he,ey⟩ := hy
  have hc : C ≠ 0 := by
    intro h
    rw [h,map_zero] at ey
    exact mul_ne_zero (RatFunc.algebraMap_ne_zero he) hz ey.symm
  refine ⟨A*E,B*C,(hA.cross hE sc).expand sc,(hB.cross hC sc).expand sc,
    mul_ne_zero hb hc,?_⟩
  rw [map_mul,map_mul,ex,ey]
  field_simp

#print axioms Small.prod
#print axioms Pair.initial
#print axioms Pair.add
#print axioms Pair.div

end ConcreteF.Budget

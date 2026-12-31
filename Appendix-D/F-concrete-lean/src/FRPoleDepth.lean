import FRPoleForce
import CRTSmall

/-!
# Arithmetic depth of the finite period tests

The bounds use only the depth of the initial constants and finite
cardinalities. In particular they include all choices of the offset
and every digit word. The probes for the return estimate are covered
separately once the scalar shift list has been fixed.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.Final.PoleData
open RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

namespace PolePair
variable {k : Type*} [Field k] {w : k} {D : PolePair k} {m n : ℕ}

structure Bounded (w : k) (n : ℕ) (D : PolePair k) : Prop where
  z : RatFunc.C D.z ∈ opSet w n
  y : RatFunc.C D.y ∈ opSet w n
  c : RatFunc.C D.c ∈ opSet w n
  r : RatFunc.C D.r ∈ opSet w n

theorem Bounded.mono (h : Bounded w n D) (le : n ≤ m) : Bounded w m D :=
  ⟨opSet_mono w le h.z, opSet_mono w le h.y, opSet_mono w le h.c, opSet_mono w le h.r⟩

theorem Bounded.lam (h : Bounded w n D) : RatFunc.C D.lam ∈ opSet w (n+3) := by
  simp only [PolePair.lam,map_sub,map_mul]
  exact opSet_sub (opSet_mono w (Nat.le_succ _) (opSet_sub h.y h.z))
    (opSet_mul (opSet_sub h.c h.z) (opSet_mono w (Nat.le_succ _) h.r))

theorem Bounded.x (h : Bounded w n D) : D.x ∈ opSet w (n+3) :=
  opSet_add (opSet_mono w (by omega) h.z)
    (opSet_mul (opSet_mono w (Nat.le_succ _) h.r) (opSet_sub (opSet_X _ _) h.z))

theorem Bounded.aux (h : Bounded w n D) : D.aux ∈ opSet w (n+6) :=
  opSet_add (opSet_mono w (by omega) h.z) (opSet_div
    (opSet_mul h.lam (opSet_mono w (by omega) (opSet_sub (opSet_X _ _) h.z)))
    (opSet_mono w (by omega) (opSet_sub (opSet_X _ _) h.c)))

theorem Bounded.listed (h : Bounded w n D) (le : n+6 ≤ m) : D.Listed (opSet w m) :=
  ⟨opSet_mono w (by omega) h.z, opSet_mono w (by omega) h.y,
    opSet_mono w (by omega) h.x, opSet_mono w le h.aux⟩

theorem Bounded.p (h : Bounded w n D) (j : Bool) :
    RatFunc.C (D.center j) ∈ opSet w n := by
  cases j
  · exact h.z
  exact h.y

theorem Bounded.direction (h : Bounded w n D) (j : Bool) : D.u j ∈ opSet w (n+7) :=
  opSet_sub h.aux (opSet_mono w (by omega) (h.p j))

theorem Bounded.tangent (h : Bounded w n D) (j : Bool) : D.w j ∈ opSet w (n+4) :=
  opSet_sub h.x (opSet_mono w (by omega) (h.p j))

theorem Bounded.ray (h : Bounded w n D) (j : Bool) {s t : k}
    (hs : RatFunc.C s ∈ opSet w m) (ht : RatFunc.C t ∈ opSet w m) :
    D.ray j (s-t) ∈ opSet w (max (n+7) (m+1) + 2) := by
  rw [PolePair.ray,map_sub]
  exact opSet_add (opSet_mono w (by omega) (h.p j))
    (opSet_mul (opSet_mono w (le_max_right _ _) (opSet_sub hs ht))
      (opSet_mono w (le_max_left _ _) (h.direction j)))

end PolePair

namespace Final.PoleData
variable {O R k C A : Type*} [CommRing O] [Field k] [CommRing R] [CommRing A]
    {w : k} {m : ℕ} {L : QuotientLift O k R} {u : A → k} {d : C → k}

theorem endpoint_mem (w : k) (m : ℕ) (z : Bool) :
    RatFunc.C (endpoint k z) ∈ opSet w m := by
  cases z
  · rw [show endpoint k false = 0 from rfl,map_zero]; exact opSet_zero _ _
  rw [show endpoint k true = 1 from rfl,map_one]; exact opSet_one _ _

omit [CommRing A] in
theorem ratio_mem (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m) (y : A × A × A) :
    RatFunc.C (ratioAt u y) ∈ opSet w (m+2) := by
  simp only [ratioAt,map_div₀,map_sub]
  exact opSet_div (opSet_sub (hu _) (hu _)) (opSet_sub (hu _) (hu _))

theorem base_mem (hl : L.SmallLifts w m) (r : R) :
    RatFunc.C (baseLift L r) ∈ opSet w m := by
  unfold baseLift
  split
  · rw [map_zero]; exact opSet_zero _ _
  split
  · rw [map_one]; exact opSet_one _ _
  exact hl _

omit [CommRing A] in
theorem increment_mem (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m)
    (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m) (z : Bool) (t : C) (y : A × A × A) :
    RatFunc.C (increment z (d t) (ratioAt u y)) ∈ opSet w (m+4) := by
  simp only [increment,map_div₀,map_sub,map_one]
  exact opSet_div
    (opSet_sub (ratio_mem hu y) (opSet_sub (opSet_one _ _) (endpoint_mem _ _ _)))
    (opSet_mono w (by omega) (opSet_sub (hd _) (endpoint_mem _ _ _)))

variable [Nontrivial R] (π : A →+* R) (c : C → R)
theorem inc_mem (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m)
    (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m) (j : Arguments C A) :
    RatFunc.C ((fromLifts L π u d c).inc j) ∈ opSet w (m+4) := by
  unfold fromLifts
  dsimp
  split
  · exact increment_mem hu hd _ _ _
  rw [map_zero]; exact opSet_zero _ _

theorem carry_mem (hl : L.SmallLifts w m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m)
    (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m) (j : R × Arguments C A) :
    RatFunc.C ((fromLifts L π u d c).carry j) ∈ opSet w (m+6) := by
  rw [carry,map_sub,map_add]
  exact opSet_sub (opSet_add (opSet_mono w (by omega) (base_mem hl _)) (inc_mem π c hu hd _))
    (opSet_mono w (by omega) (base_mem hl _))

variable [Fintype R] [Fintype C] [Fintype A]

def shiftDepth (m : ℕ) (R A C : Type*) [Fintype R] [Fintype A] [Fintype C] :=
  m + Fintype.card (Codes R A C) + 4 * Fintype.card R +
    Fintype.card (R × Arguments C A) + 8

theorem word_depth (hl : L.SmallLifts w m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m)
    (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m)
    {n : ℕ} (hn : n ≤ Fintype.card (Codes R A C)) (a : Word R (Arguments C A)) :
    RatFunc.C ((fromLifts L π u d c).shift (n • (Fintype.card R : k)) a) ∈
      opSet w (shiftDepth m R A C) := by
  let h := m + Fintype.card (Codes R A C) + 4 * Fintype.card R + 7
  have off : RatFunc.C (n • (Fintype.card R : k)) ∈ opSet w h := by
    rw [nsmul_eq_mul,map_mul,map_natCast,map_natCast]
    exact opSet_mul (opSet_mono w (by omega) (CRT.nat_depth w _))
      (opSet_mono w (by omega) (CRT.nat_depth w _))
  let f (j : R × Arguments C A) :=
    RatFunc.C ((a j).val • (fromLifts L π u d c).carry j)
  have term (j : R × Arguments C A) : f j ∈ opSet w h := by
    have l := (a j).isLt
    unfold f
    rw [nsmul_eq_mul,map_mul,map_natCast]
    exact opSet_mul (opSet_mono w (by omega) (CRT.nat_depth _ _))
      (opSet_mono w (by omega) (carry_mem π c hl hu hd j))
  have sum := CRT.sum_depth w h Finset.univ f (fun j _ => term j)
  rw [Finset.card_univ] at sum
  rw [shift,digitShift,map_add,map_sum,
    show shiftDepth m R A C = h + Fintype.card (R × Arguments C A) + 1 by
      unfold shiftDepth h; omega]
  exact opSet_add (opSet_mono w (by omega) off) sum

#print axioms word_depth
end Final.PoleData
end ConcreteF

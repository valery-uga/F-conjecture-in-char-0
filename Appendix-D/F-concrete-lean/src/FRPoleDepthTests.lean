import FRPoleDepth
import LocalHessePeriods

/-!
# Every pole comparison lies in an explicit finite arithmetic level

The one application of a support theorem needed at the end is on the
horizontal triangle in the preceding comparison. All its vertices have
bounded arithmetic depth, including in the presence of repeated poles,
invalid denominators in the unused ratio requests and repeated CRT indices.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.Final.PoleData
open RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.Final.PoleData

variable {O R k C A : Type*} [CommRing O] [Field k] [CommRing R] [CommRing A]
    {w : k} {m : ℕ} {L : QuotientLift O k R} {u : A → k} {d : C → k}

omit [CommRing A] in
theorem compare_bounded (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m)
    (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m)
    (z : Bool) (t : C) (y : A × A × A) {r : k}
    (hr : RatFunc.C r ∈ opSet w (m+4)) (j : Bool) :
    PolePair.Bounded w (m+5) (PolePair.compare z (d t) (ratioAt u y) r j) := by
  cases j
  · change PolePair.Bounded w _ (PolePair.first z (d t) r)
    refine ⟨endpoint_mem _ _ _,?_,opSet_mono _ (show m ≤ m+5 by omega) (hd t),
      opSet_mono _ (Nat.le_succ _) hr⟩
    rw [PolePair.first]
    dsimp
    rw [map_sub,map_one]
    exact opSet_sub (opSet_one _ _) (endpoint_mem _ _ _)
  change PolePair.Bounded w _ (PolePair.second z (d t) (ratioAt u y) r)
  refine ⟨endpoint_mem _ _ _,opSet_mono _ (show m+2 ≤ m+5 by omega) (ratio_mem hu y),
    opSet_mono _ (show m ≤ m+5 by omega) (hd t),?_⟩
  change RatFunc.C (r + increment z (d t) (ratioAt u y)) ∈ _
  rw [map_add]
  exact opSet_add hr (increment_mem hu hd z t y)

variable [Fintype R] [Fintype C] [Fintype A] [Nontrivial R]
    {π : A →+* R} {c : C → R} {ξ : k}

theorem shift_bounded (hl : L.SmallLifts w m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m) (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m)
    (hoff : ValidPeriodOffset L π u d c ξ) (a : Word R (Arguments C A)) :
    RatFunc.C ((fromLifts L π u d c).shift ξ a) ∈ opSet w (shiftDepth m R A C) := by
  obtain ⟨n,hn,rfl,_⟩ := hoff
  exact word_depth π c hl hu hd hn a

theorem pair_bounded (hl : L.SmallLifts w m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m) (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m)
    (hoff : ValidPeriodOffset L π u d c ξ) (t : C) (q : Check R A C) :
    PolePair.Bounded w (shiftDepth m R A C + 5)
      ((fromLifts L π u d c).pair u d ξ t q) := by
  have big : m ≤ shiftDepth m R A C := by unfold shiftDepth; omega
  apply compare_bounded (fun i => opSet_mono w big (hu i)) (fun i => opSet_mono w big (hd i))
  rw [map_add]
  exact opSet_mono w (show shiftDepth m R A C + 1 ≤ shiftDepth m R A C + 4 by omega)
    (opSet_add (opSet_mono w big (base_mem hl _)) (shift_bounded hl hu hd hoff _))

theorem pair_listed (hl : L.SmallLifts w m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m) (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m)
    (hoff : ValidPeriodOffset L π u d c ξ) (t : C) (q : Check R A C) {n : ℕ}
    (size : shiftDepth m R A C + 11 ≤ n) :
    ((fromLifts L π u d c).pair u d ξ t q).Listed (opSet w n) :=
  (pair_bounded hl hu hd hoff t q).listed size

theorem period_shifts (hl : L.SmallLifts w m)
    (hu : ∀ i, RatFunc.C (u i) ∈ opSet w m) (hd : ∀ i, RatFunc.C (d i) ∈ opSet w m)
    (hoff : ValidPeriodOffset L π u d c ξ) (z : Bool) (a : Word R (Arguments C A)) :
    let s := (fromLifts L π u d c).shift ξ a
    Table.poleRay z s ∈ opSet w (shiftDepth m R A C + 3) ∧
    Table.poleRay z (1+s) ∈ opSet w (shiftDepth m R A C + 3) := by
  intro s
  have hs : RatFunc.C s ∈ opSet w (shiftDepth m R A C) :=
    shift_bounded hl hu hd hoff a
  have next : RatFunc.C (1+s) ∈ opSet w (shiftDepth m R A C + 1) := by
    rw [map_add,map_one]
    exact opSet_add (opSet_one _ _) hs
  exact ⟨opSet_add (endpoint_mem _ _ _) (opSet_mul (opSet_mono w (Nat.le_succ _) hs)
    (opSet_sub (opSet_X _ _) (endpoint_mem _ _ _))),
    opSet_add (endpoint_mem _ _ _) (opSet_mul next (opSet_sub (opSet_X _ _) (endpoint_mem _ _ _)))⟩

#print axioms pair_bounded
#print axioms pair_listed
#print axioms period_shifts
end ConcreteF.Final.PoleData

import ArchActivity

/-! The last horizontal offer still has room for every affine return experiment in the mesh. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Assembly
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)
variable {J : ℕ}

variable {Y : ℕ} {o : Initial.Offer T x} {ι : Fin 2}

abbrev ThirdCall (T : Table Ground) (x w v : ℕ) :=
  Call T x (baseShift 0) v (timeThree v)
    (commonLevel (seed x)) (45*loss (seed x)) (2*loss (budgetThree w))

theorem old_room (w : ℕ) : E (E w) ≤ timeThree w :=
  (Price.budget (E_le_jump 0 _)).trans (jump_order (by decide : 1 ≤ 101415) _)

theorem third_low (w : ℕ) :
    jump 1011 (recordDepth w) ≤ budgetThree w := jump_comp (by decide) (by decide)

theorem third_result (core : Nested T) (hx : Outer x)
    (o : Initial.Offer T x) (live : Initial.Live o) (l : Fin 2) (ν : InfinitePlace Ground)
    (old : o.w l ≤ r) (low : budgetTwo r ≤ w) (bound : timeTwo w ≤ jump 620000 (o.w l)) :
    ∃ v, budgetThree w ≤ v ∧ timeThree v ≤ gridDepth w ∧
      ∃ a : ThirdCall T x w v, mass T.wt (fun i => exposed o l ν i ∧ ¬a.covered ν i) ≤
        46*loss (seed x) := by
  have big := hx.large
  have origin := ((early_call hx o live l).1.trans old)
  have rw := ((jump 1300).grows _).trans low
  have xw := origin.trans rw
  have hi := (big.trans ((jump 40).grows _)).trans xw
  have cap : gridDepth w ≤ jump 620000 (o.w l) :=
    ((Nat.le_add_right _ 10).trans (grid_time hi).2).trans bound
  have paid := cap.trans ((o.cost l).trans (Initial.long hx))
  have h := (jump 1011).mono (xw.trans ((jump 100).grows _))
  have low3 := h.trans (third_low w)
  have base : C (0:Ground) ∈ opSet omegaK x := by rw [map_zero]; exact opSet_zero _ _
  have before : x+2 ≤ seed x :=
    cushion big (by decide : 0 < 40) ((jump 0).grows _) (by decide)
  obtain ⟨v,bv,price,⟨a⟩⟩ := call core (small_baseShift base) big before low3
    100000 ((third_clock w).trans paid)
  have actual := price.trans (third_clock w)
  have limit := (old_room v).trans (actual.trans cap)
  have ov := old.trans (rw.trans (((jump 2000).grows _).trans bv))
  exact ⟨v,bv,actual,a,align core.env.charts.core hx o l ν a low3 bv ov limit (old_room v)⟩

theorem compare_second (core : Core T) (big : primeP ≤ x) (xr : seed x ≤ r)
    (low : budgetTwo r ≤ w) (room : timeTwo w ≤ actionDepth)
    {v : ℕ} (late : budgetThree w ≤ v) (cost : timeThree v ≤ gridDepth w)
    (a : Second T r w) (f : ThirdCall T x w v) (ν : InfinitePlace Ground) :
    mass T.wt (fun i => (childAt T x i ∧ T.colors i (W (shiftQ r)) = T.colors i X ∧
      f.covered ν i) ∧ ¬a.covered ν i) ≤ 46*loss (seed x) := by
  have hi := big.trans ((jump 40).grows _)
  have hr := hi.trans xr
  have hw := hr.trans (((jump 1300).grows _).trans low)
  have early := xr.trans ((jump 40).grows _)
  have xy := ((jump 40).grows _).trans early
  have lim := (old_room v).trans (cost.trans ((Nat.le_add_right _ 10).trans (grid_time hw).2))
  have paid := ((E.grows _).trans (E.grows _)).trans (lim.trans room)
  have c := align_second core big xy ν (shift_at hr).cast a f (second_low r) low
    ((jump 2000).grows w) late paid lim (old_room v)
  simp_rw [var_eq] at c
  exact c.trans (mul_le_mul_of_nonneg_left
    (WordEst.inv_mono (p100 hi) ((jump 40).mono xy)) (by norm_num))

#print axioms third_result
end ConcreteF.Windows.Arch.Assembly


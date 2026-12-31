import ArchSchedule

/-! Compute the inactive candidates before the first observation, then make all boundary requests. -/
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

def shiftQ (r : ℕ) := radius (denom r)
def boundary (T : Table Ground) (Z : Finset ℚ) (r : ℕ) (i : T.Active) :=
  fixed (shiftQ r) (T.colors i) ∧ Mesh.Named (shiftQ r) (far r) Z (T.colors i)

theorem first_result (core : Nested T) (hx : Outer x) (o : Initial.Offer T x) (live : Initial.Live o)
    (l : Fin 2) (ν : InfinitePlace Ground) :
    ∃ r, o.w l ≤ r ∧ timeOne r ≤ jump 620000 (o.w l) ∧
    ∃ Z : Finset ℚ, ListBound Z (candidateSize (o.w l)) ∧
      mass T.wt (fun i => exposed o l ν i ∧ ¬boundary T Z r i) ≤ 48*loss (seed x) := by
  obtain ⟨Z,size,miss⟩ := find_candidates core.env.charts.core hx o live l ν
  obtain ⟨sw,ma,low,early,wide⟩ := early_call hx o live l
  have cap := (o.cost l).trans (Initial.long hx)
  have lim := first_clock (o.w l)
  have base : C (0:Ground) ∈ opSet omegaK x := by rw [map_zero]; exact opSet_zero _ _
  have hi := hx.large
  have hs : primeP ≤ seed x := hi.trans ((jump 40).grows _)
  have before : x+2 ≤ seed x :=
    cushion hi (by decide : 0 < 40) ((jump 0).grows _) (by decide)
  obtain ⟨r,br,paid,⟨a⟩⟩ := call core (small_baseShift base) hi before low 500000 (lim.trans cap)
  have budget := paid.trans lim
  have wr := ((jump 1200).grows _).trans br
  have hr := hs.trans (sw.trans wr)
  have old : E (E r) ≤ timeOne r := (Price.budget (E_le_jump 0 _)).trans
    (jump_order (by decide : 1 ≤ 501415) _)
  have one := align core.env.charts.core hx o l ν a low br wr (old.trans budget) old
  have obs := a.observe core.env.charts.core hs ma early br base (wide.trans br) (budget.trans cap) ν
  have obs0 : observed T (a.good ν) ((0:ℚ):Ground) ν (accuracyOne (o.w l)) r 500000 := by
    rw [Rat.cast_zero]; exact obs
  let A := fun i => exposed o l ν i ∧ a.covered ν i
  have test : Quiet T A 0 (aperture r) (testCap 500000 r) (loss (accuracyOne (o.w l))) := by
    intro k u v hu hv su sv
    exact (mass_mono T.wt_nn (fun i h =>
      ⟨⟨zero_eligible i h.1.1.1,h.1.2⟩,h.2⟩)).trans (quiet hr obs0 k u v hu hv su sv)
  have cfg := first_data hr wr
  have fit : far r + 6 ≤ testCap 500000 r :=
    cushion hr (by decide : 32 < 500000+1400) le_rfl (by decide)
  have hfit : denom r + 3 ≤ testCap 500000 r :=
    (Nat.add_le_add cfg.order (by decide : 3 ≤ 6)).trans fit
  have f := four cfg hfit test
  have nn := (pos (hs.trans (sw.trans ((jump 20).grows _)))).le
  have named := named_cost cfg fit test size nn
    ((mass_mono T.wt_nn (fun _ h => ⟨h.1.1,h.2⟩)).trans miss)
  have cost := first_fee hs (sw.trans ((jump 10).grows _))
    ((E_le_jump 0 _).trans (jump_comp (by decide : 0 < 20) (by decide : 10 < 20)))
  refine ⟨r,wr,budget,Z,size,(mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn one (mass_or T.wt_nn f named)).trans ?_)⟩
  · rintro i ⟨on,no⟩
    by_cases cov : a.covered ν i
    · have e : A i := ⟨on,cov⟩
      by_cases h : fixed (shiftQ r) (T.colors i)
      · exact .inr (.inr ⟨e,fun y => no ⟨h,y⟩⟩)
      exact .inr (.inl ⟨e,h⟩)
    exact .inl ⟨on,cov⟩
  unfold candidateSize accuracyOne
  linarith only [cost]

#print axioms first_result
end ConcreteF.Windows.Arch.Assembly


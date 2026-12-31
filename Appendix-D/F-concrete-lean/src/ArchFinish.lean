import ArchRecords

/-! Exclude every complex label on the initial offer and discharge the remaining analytic hypothesis. -/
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

theorem no_infinite (core : Nested T) (hx : Outer x)
    (o : Initial.Offer T x) (live : Initial.Live o) (l : Fin 2) (ν : InfinitePlace Ground) :
    mass T.wt (exposed o l ν) ≤ Initial.complexCost := by
  have h := hx.large
  have hi : primeP ≤ seed x := h.trans ((jump 40).grows _)
  have original := (o.cost l).trans (Initial.long hx)
  obtain ⟨r,old,kr,Z,sz,miss⟩ := first_result core hx o live l ν
  have xr := (early_call hx o live l).1.trans old
  have hr := hi.trans xr
  obtain ⟨w,low,kw,a,obs⟩ := second_result core hr (kr.trans original) ν
  have top := kw.trans kr
  have paid := top.trans original
  have inactive := active_cost core.env.charts.core h xr low paid a obs
  obtain ⟨v,late,kv,f,third⟩ := third_result core hx o live l ν old low top
  have second := compare_second core.env.charts.core h xr low paid late kv a f ν
  have rem := records core hx o live l ν old low paid sz late kv f
  have total := mass_or T.wt_nn miss (mass_or T.wt_nn third
    (mass_or T.wt_nn second (mass_or T.wt_nn inactive rem)))
  refine (mass_mono T.wt_nn ?_).trans
    (total.trans ((show 48*loss (seed x) + (46*loss (seed x) +
       (46*loss (seed x) + (loss (seed x)+loss (seed x)))) ≤ 200*loss (seed x) by
      linarith only [pos hi]).trans (complex_fee h)))
  intro i on
  by_cases b : boundary T Z r i
  · right
    by_cases three : f.covered ν i
    · right
      have same := b.1.1
      by_cases two : a.covered ν i
      · right
        by_cases act : ball T r w i
        · exact .inr ⟨on,b,three,act⟩
        have xy := ((jump 40).grows x).trans (xr.trans ((jump 40).grows _))
        exact .inl ⟨⟨translated (shift_at hr).cast xy i on.1 (by rwa [var_eq]),two⟩,act⟩
      exact .inl ⟨⟨on.1,same,three⟩,two⟩
    exact .inl ⟨on,three⟩
  exact .inl ⟨on,b⟩

theorem complex_estimate (T : Table Ground) (core : Nested T) : ComplexEstimate T := by
  intro x hx o live
  exact Initial.small_total o (no_infinite core hx o live)

theorem proposed : checkProposed = true :=
  Observe.positive_of_complex complex_estimate

#print axioms proposed
end ConcreteF.Windows.Arch.Assembly


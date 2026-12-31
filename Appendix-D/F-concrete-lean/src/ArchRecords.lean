import ArchThird

/-! Sum the per-record bounds only after the second width and the mesh size have been fixed. -/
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

variable {v₃ : ℕ}

def survived (o : Initial.Offer T x) (l : Fin 2) (ν : InfinitePlace Ground)
    (Z : Finset ℚ) (r : ℕ) (f : ThirdCall T x w v₃) (i : T.Active) :=
  exposed o l ν i ∧ boundary T Z r i ∧ f.covered ν i ∧ ball T r w i

theorem records (core : Nested T) (hx : Outer x)
    (o : Initial.Offer T x) (live : Initial.Live o) (l : Fin 2) (ν : InfinitePlace Ground)
    (old : o.w l ≤ r) (low : budgetTwo r ≤ w)
    (room : timeTwo w ≤ actionDepth) (sz : ListBound Z (candidateSize (o.w l)))
    (late : budgetThree w ≤ v₃) (cost : timeThree v₃ ≤ gridDepth w)
    (f : ThirdCall T x w v₃) :
    mass T.wt (survived o l ν Z r f) ≤ loss (seed x) := by
  have big := hx.large
  have hs : primeP ≤ seed x := big.trans ((jump 40).grows _)
  have xr := (early_call hx o live l).1.trans old
  have hr := hs.trans xr
  obtain ⟨cfg,card,mw,rw⟩ := mesh_data hr old low sz
  have first := first_data hr old
  have hw := hr.trans rw
  have wd : w ≤ recordDepth w := (jump 100).grows _
  have xu := xr.trans (rw.trans wd)
  have deep : intervals w + 22 ≤ recordDepth w :=
    cushion hw (by decide : 40 < 100) le_rfl (by decide)
  have dg : recordDepth w ≤ gridDepth w := jump_order (by decide : 100 ≤ 130000) _
  have paid := (grid_time hw).2.trans room
  have ng : intervals w + 9 ≤ gridDepth w :=
    (Nat.add_le_add le_rfl (by decide : 9 ≤ 22)).trans (deep.trans dg)
  have nv : intervals w + 16 ≤ actionDepth :=
    (Nat.add_le_add le_rfl (by decide : 16 ≤ 22)).trans
      (deep.trans (dg.trans ((Nat.le_add_right _ 10).trans paid)))
  have qv : timeThree v₃ ≤ actionDepth := cost.trans ((Nat.le_add_right _ 10).trans paid)
  have h3 : jump 5000 v₃ ≤ timeThree v₃ := jump_order (by decide : 5000 ≤ 101415) _
  have lu : meshDenom w ≤ recordDepth w := jump_order (by decide : 30 ≤ 100) _
  let B := fun (j : Mesh.Index (intervals w) Z) (i : T.Active) =>
    survived o l ν Z r f i ∧ (cfg.record j).occurs (shiftQ r) (T.colors i)
  have each (j) : mass T.wt (B j) ≤ 36*loss (recordDepth w) := by
    refine Walk.eliminate (A:=B j) (ν:=ν) core big xu (third_low w) late h3 qv f (cfg.record j)
      cfg.path (cfg.short.mono (Nat.le_add_right _ 9)) (mw.trans wd) lu deep
      (h3.trans cost) paid ?_ ?_ ?_ ?_ ?_
    · exact fun _ h => h.1.1.1
    · exact fun _ h => h.1.2.2.1
    · exact fun _ h => h.1.2.1.1
    · exact fun _ h => h.2
    exact fun _ h => h.1.2.2.2
  have price : E (intervals w) ≤ recordDepth w :=
    (E_le_jump 0 _).trans (jump_comp (by decide : 0 < 100) (by decide : 40 < 100))
  have inv : seed x ≤ intervals w := xr.trans (rw.trans ((jump 40).grows _))
  refine (Pencil.mass_pos T.wt_nn ?_).trans ((mass_exists_le T.wt T.wt_nn B).trans
    ((Finset.sum_le_sum fun j _ => each j).trans ?_))
  · intro i pos hit
    obtain ⟨j,hj⟩ := Mesh.detect core.env.charts.core i pos cfg first sz nv ng
      (Regular.cover_base _ _ _ hit.1.1) hit.2.1.1 hit.2.1.2 hit.2.2.2
    exact ⟨j,hit,hj⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact record_fee hs inv price card

#print axioms records
end ConcreteF.Windows.Arch.Assembly


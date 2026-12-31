import ArchConflict

/-! Quantitative comparison of a selected archimedean label with the first and last horizontal offers. -/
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
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}

def seed (x : ℕ) := jump 40 x
def matchAt (u : ℕ) := jump 600 u

theorem call_rate (big : primeP ≤ u) (low : jump 1011 u ≤ b) :
    jump 1000 (matchAt u) ≤ b ∧ 2*loss b ≤ initialRate (matchAt u) ∧
    highLevel (matchAt u) ≤ commonLevel u ∧ loss (matchAt u) ≤ loss u := by
  have h : jump 1000 (matchAt u) ≤ jump 1001 u := jump_comp (by decide) (by decide)
  have price : P (jump 1000 (matchAt u)) ≤ b := (P_le_jump 0 _).trans
    (((jump 0).mono h).trans ((jump_comp (by decide : 0 < 1011) (by decide)).trans low))
  have large := big.trans (((jump 600).grows _).trans ((jump 1000).grows _))
  have s := (E_le_jump 0 (starIndex u)).trans
    ((jump_comp (by decide : 0 < 600) (by decide : 585 < 600)).trans ((jump 200).grows _))
  refine ⟨(P.grows _).trans price,?_,WordEst.inv_mono (p100 (big.trans
    (((jump 585).grows _).trans (E.grows _)))) s,WordEst.inv_mono (p100 big) ((jump 600).grows _)⟩
  simpa only [initialRate,matchAt,Nat.cast_ofNat] using
    multiplied_inv large (primeP_prime.two_le.trans large) price

theorem zero_base : baseShift (0:Ground) = 1 := by
  ext1 z; simp

theorem zero_eligible (i : T.Active) (e : childAt T x i) : eligible T x (baseShift 0) i := by
  unfold eligible childAt
  rw [show (frame T (baseShift 0)).colors (frameRow T (baseShift 0) i) =
    T.colors i ∘ baseShift 0 from funext (frame_colors _ _ i)]
  simpa only [childAt,zero_base,Equiv.Perm.coe_one,Function.comp_id] using e

def exposed (o : Initial.Offer T x) (l : Fin 2) (ν : InfinitePlace Ground) (i : T.Active) :=
  childAt T x i ∧ Initial.SeenAt o l (Initial.arch o ν) i

theorem align (core : Core T) (hx : Outer x) (o : Initial.Offer T x)
    (l : Fin 2) (ν : InfinitePlace Ground)
    (a : Call T x (baseShift 0) r n (commonLevel (seed x)) (45*loss (seed x)) (2*loss b))
    (low : jump 1011 (seed x) ≤ b) (br : b ≤ r) (old : o.w l ≤ r)
    (past : E (E r) ≤ jump 620000 (o.w l)) (dep : E (E r) ≤ n) :
    mass T.wt (fun i => exposed o l ν i ∧ ¬a.covered ν i) ≤ 46*loss (seed x) := by
  have hi := hx.large
  have hu := hi.trans ((jump 40).grows _)
  have hb := hu.trans (((jump 1011).grows _).trans low)
  have hq := hu.trans ((jump 600).grows _)
  obtain ⟨qb,rate,lev,inv⟩ := call_rate (u:=seed x) hu low
  have qo : jump 1000 (matchAt (seed x)) ≤ jump 10000 x :=
    (jump_comp (by decide : 1000 < 1001) (by decide : 600 < 1001)).trans
      (jump_comp (by decide) (by decide : 40 < 10000))
  have po : Initial.tolerance x ≤ initialRate (matchAt (seed x)) :=
    WordEst.inv_mono (p100 (hq.trans ((jump 1000).grows _))) qo
  have pw := o.big.trans ((E.grows _).trans (o.earlier l))
  have sr := (E.grows _).trans ((o.earlier l).trans old)
  have room := (E.grows _).trans ((E.grows _).trans (past.trans ((o.cost l).trans (Initial.long hx))))
  have level : highLevel (matchAt (seed x)) ≤ Regular.level x Initial.loss :=
    (WordEst.inv_mono (p100 (hi.trans ((E.grows _).trans (P.grows _))))
      ((P_le_jump 0 _).trans (((jump 0).mono (E_le_jump 0 _)).trans
        ((jump_comp (by decide : 0 < 40) (by decide : 0 < 40)).trans
          (((jump 600).grows _).trans ((jump 200).grows _)))))).trans (Initial.level hx).2.2
  have nn : 0 ≤ Initial.tolerance x := inv_nonneg.mpr (Nat.cast_nonneg _)
  have placed' : placed T 1 o.s (jump 620000 (o.w l)) (o.w l) (Initial.tolerance x) (o.y l) := by
    unfold placed
    rw [show Row.motion (1:RatFunc Ground) = Signed.moveConst by funext z; simp [Row.motion,Signed.moveConst]]
    exact Family.relax T (o.family l) nn le_rfl (fun _ => Finset.subset_union_left)
  have price := a.compare (A:=exposed o l ν) (ν:=ν) core hq (qb.trans br) room sr old pw
    (hb.trans br) le_rfl dep past (mul_nonneg (by norm_num) (pos hb).le) rate nn po lev level placed'
    (fun _ h => h.1.2.mono (plane_mono (((jump 40).grows _).trans ((jump 600).grows _))))
    (fun i h => zero_eligible i h.1) (fun _ h => h.2)
  exact price.trans ((add_le_add le_rfl inv).trans_eq (by ring))

#print axioms align
end ConcreteF.Windows.Arch


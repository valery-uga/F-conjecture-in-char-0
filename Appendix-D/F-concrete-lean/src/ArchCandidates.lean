import ArchMissing

/-! The arithmetic depth, size and number of all inactive candidates are bounded before the first observation. -/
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
variable {a e z h s₀ : ℚ}

open Invariant
open ConcreteF.TriEnergy.Residual.FixedField (frameSize frame_big)
open JointWindow (UnitVector Across)
variable {f : ↥(sites s) → T.Point → ℝ} {g : R} {l : Fin 2}

def candidateSize (w : ℕ) := jump 10 w

structure ListBound (Z : Finset ℚ) (d : ℕ) : Prop where
  card : Z.card ≤ d
  small : ∀ z ∈ Z, Short d z
  value : ∀ z ∈ Z, |z| ≤ d

theorem list_price {N : ℕ} (big : primeP ≤ w) (hn : 0 < N) (sn : N ≤ E (E w)) :
    length N (E w)+1 ≤ candidateSize w ∧ ListBound (candidates N (E w)) (candidateSize w) := by
  have a := big.trans (E.grows _)
  have b := a.trans (E.grows _)
  have m := (CRT.Within.start (primeP_prime.two_le.trans b) (E.grows (E w)))
  have n := CRT.Within.start (primeP_prime.two_le.trans b) sn
  have e := primeP_prime.pos.trans_le a
  have q := (m.mul (n.pow m))
  have up : E (E (E w)) ≤ candidateSize w :=
    (Price.budget (Price.budget (E_le_jump 0 w))).trans (jump_order (by decide : 2 ≤ 10) w)
  have limit : length N (E w)+1 ≤ candidateSize w :=
    (q.add (m.weaken e)).pay (by have := p100 b; omega) |>.trans up
  refine ⟨limit,⟨?_,?_,?_⟩⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_range,Finset.card_range]
    exact (m.mul q).pay (by have := p100 b; omega) |>.trans up
  · intro z hz
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp mem
    exact (sample_small hn e (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mono limit
  intro z hz
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hz
  exact (sample_bounded hn (Finset.mem_range.mp (Finset.mem_product.mp mem).2)).trans
    (Nat.cast_le.mpr ((Nat.le_succ _).trans limit))

theorem find_candidates (core : Core T) (hx : Outer x) (o : Initial.Offer T x) (live : Initial.Live o)
    (l : Fin 2) (ν : InfinitePlace Ground) :
    ∃ Z : Finset ℚ, ListBound Z (candidateSize (o.w l)) ∧
      mass T.wt (fun i => exposed o l ν i ∧ ¬∃ z ∈ Z, T.colors i (z:R) = 0) ≤ loss (seed x) := by
  have hi : primeP ≤ seed x := hx.large.trans ((jump 40).grows _)
  have low := (E.grows _).trans (o.earlier l)
  have big := o.big.trans low
  have ac := (initial_pay hx).1.trans (live.1.trans low)
  have lim : candidateSize (o.w l) + candidateSize (o.w l) + 18 ≤ actionDepth := by
    have hd : 100 ≤ candidateSize (o.w l) := (p100 big).trans ((jump 10).grows _)
    have h := Nat.mul_le_mul_left (10*candidateSize (o.w l)) hd
    refine le_trans ?_ ((WordEst.extra hd).trans ((P_le_jump 0 _).trans
      ((jump_comp (by decide : 0 < 620000) (by decide : 10 < 620000)).trans
        ((o.cost l).trans (Initial.long hx)))))
    omega
  have bf := (frame_big hi).trans (E.grows _)
  have cost : 4*loss (E (o.w l)) ≤ Invariant.drift (frameSize (seed x)) ^ 2 := by
    have pw := (Budget.ground_le_E _).trans (E.mono ac)
    refine le_trans ?_ (drift_low (frame_big hi)).1
    simpa only [Nat.cast_ofNat,loss] using multiplied_inv bf ((by decide : 4 ≤ 100).trans (p100 bf)) pw
  obtain ⟨N,hn,sn,r,eq,test⟩ := scale_test core hx o live l ν
  obtain ⟨price,bound⟩ := list_price big hn sn
  exact ⟨_,bound,missing core hi hn (primeP_prime.pos.trans_le (big.trans (E.grows _)))
    price lim r eq test cost (fun _ e => e.1)⟩

#print axioms find_candidates
end ConcreteF.Windows.Arch


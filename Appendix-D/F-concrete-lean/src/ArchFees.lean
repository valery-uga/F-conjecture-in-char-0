import WalkEliminate

/-! Convert the finite numbers of candidates, records, and grids to error bounds. -/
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

theorem fee {m k : ℕ} (big : primeP ≤ x) (xd : x ≤ d) (late : E d ≤ y)
    (size : Within d k m) (price : k+1 ≤ d) :
    (m:ℝ)*loss y ≤ loss x := by
  have cap := ((size.mul (Within.start size.base xd)).pay price).trans late
  have hp := primeP_prime.pos.trans_le big
  have h := hp.trans_le (xd.trans ((E.grows _).trans late))
  rw [loss,loss,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast cap

theorem first_fee (big : primeP ≤ x) (xd : x ≤ d) (late : E d ≤ y) :
    (4+2*(d:ℝ))*loss y ≤ loss x := by
  have hi := big.trans xd
  have h := p100 hi
  have a := Within.start (primeP_prime.two_le.trans hi) (le_refl d)
  have z := (a.weaken (by omega : 4 ≤ d)).add ((a.weaken (by omega : 2 ≤ d)).mul a)
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] using fee big xd late z (by omega)

theorem grid_fee (big : primeP ≤ x) (xd : x ≤ M) (late : E M ≤ y) :
    6*Dom.factor M*loss y ≤ loss x := by
  have hi := big.trans xd
  have h := p100 hi
  have a := Within.start (primeP_prime.two_le.trans hi) (le_refl M)
  have v := (a.weaken (by omega : 3 ≤ M)).mul (a.add (a.weaken (by omega : 4 ≤ M)))
  have z := (a.weaken (by omega : 6 ≤ M)).mul ((v.mul a).pow (a.weaken (by omega : 2 ≤ M)))
  simpa only [Dom.factor,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    fee big xd late z (by omega)

theorem record_fee (big : primeP ≤ x) (xd : x ≤ N) (late : E N ≤ u)
    (bound : Z.card ≤ N) :
    (Fintype.card (Mesh.Index N Z):ℝ)*(36*loss u) ≤ loss x := by
  have hi := big.trans xd
  have h := p100 hi
  have a := Within.start (primeP_prime.two_le.trans hi) (le_refl N)
  have v := (((a.weaken (by omega : 4 ≤ N)).mul a).mul a).weaken (Mesh.index_size bound le_rfl)
  have k := v.mul (a.weaken (by omega : 36 ≤ N))
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using fee big xd late k (by omega)

theorem complex_fee (big : primeP ≤ x) : 200*loss (seed x) ≤ Initial.complexCost := by
  have h := huge big
  have hi := p100 big
  have c : Fintype.card (InfinitePlace Ground) ≤ x := by exact_mod_cast Lattice.arch_count_le big
  have a := Within.start (primeP_prime.two_le.trans big) (le_refl x)
  have k := a.weaken (by omega : 2 ≤ x)
  have v := (k.mul (a.weaken c)).add (a.weaken (by omega : 1 ≤ x))
  have power := k.pow (a.weaken (by omega : 30 ≤ x))
  have bound := (((a.weaken (by omega : 200 ≤ x)).mul power).mul
    ((a.weaken (by omega : 4 ≤ x)).mul v))
  have cap := (bound.pay (by omega)).trans (E_le_jump 40 _)
  have eq : 200*2^30*(4*(2*(Fintype.card (InfinitePlace Ground):ℝ)+1)) ≤ (seed x:ℝ) := by
    exact_mod_cast cap
  have p := primeP_prime.pos.trans_le (big.trans ((jump 40).grows _))
  unfold Initial.complexCost Initial.ComplexTests allowance loss
  rw [Fintype.card_prod,Fintype.card_fin]
  push_cast
  have pos : (0:ℝ) < seed x := Nat.cast_pos.mpr p
  field_simp
  linarith only [eq]

#print axioms complex_fee
end ConcreteF.Windows.Arch.Assembly


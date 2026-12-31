import RayMatrixDefs
import RayLaw

/-! # Uniform affine laws for an arbitrary later test depth -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {w r s : k} {d a : ℕ} {Z : Law k} {ε : ℝ}

structure AffineAt (w : k) (d : ℕ) (Z : Law k) : Prop where
  small : ∀ z ∈ Z.support, RatFunc.C z ∈ opSet w (E (E d))
  atom : ∀ z, Z.p z ≤ (d:ℝ)⁻¹
  change : ∀ r b : k, r ≠ 0 → RatFunc.C r ∈ opSet w d → RatFunc.C b ∈ opSet w d →
    Change Z (d:ℝ)⁻¹ (fun z => r*z+b)

theorem affine_at [CharZero k] (w : k) (hd : 100 ≤ d) :
    ∃ Z, AffineAt w d Z := by
  obtain ⟨A,h1,h2,h3⟩ := Law.affine w hd
  exact ⟨A,h1,h2,h3⟩

theorem Change.weaken {ε' : ℝ} {m : k → k} (a : Change Z ε m) (h : ε ≤ ε') :
    Change Z ε' m := fun f hf => (a f hf).trans h

theorem AffineAt.scale (A : AffineAt w d Z) (he : (d:ℝ)⁻¹ ≤ ε)
    (nz : r ≠ 0) (hr : RatFunc.C r ∈ opSet w d) : Scale Z ε r := by
  have a := A.change r 0 nz hr (by rw [map_zero]; exact opSet_zero _ _)
  simp only [add_zero] at a
  exact a.weaken he

theorem AffineAt.trans (A : AffineAt w d Z) (he : (d:ℝ)⁻¹ ≤ ε)
    (hs : RatFunc.C s ∈ opSet w d) : Trans Z ε s := by
  have a := A.change 1 s one_ne_zero (by rw [map_one]; exact opSet_one _ _) hs
  simp only [one_mul] at a
  exact a.weaken he

theorem AffineAt.point (A : AffineAt w d Z) (he : (d:ℝ)⁻¹ ≤ ε) (x : k) :
    Z.avg (fun z => flag (z = x)) ≤ ε :=
  (Z.atom (inv_nonneg.mpr (Nat.cast_nonneg d)) A.atom x).trans he

theorem inv_rate {b d : ℕ} (hb : 100 ≤ b) (bd : b ≤ d) (h : (b:ℝ)⁻¹ ≤ ε) :
    (d:ℝ)⁻¹ ≤ ε :=
  (inv_anti₀ (Nat.cast_pos.mpr (by omega : 0 < b)) (Nat.cast_le.mpr bd)).trans h

def xSet (T : ℕ → Law k) (L : ℕ) :=
  (Finset.range L).biUnion fun j => (T (j+1)).support

def pairSet (T : ℕ → Law k) (H : Law k) (L : ℕ) :=
  (((xSet T L) ×ˢ H.support).image (fun e => (e.1,e.2+e.1))).filter (fun e => e.2 ≠ 0)

variable {T : ℕ → Law k} {H R : Law k} {M L : ℕ} {δ : ℝ}

theorem mem_pairSet {e : k × k} :
    e ∈ pairSet T H L ↔ Allowed T H L e := by
  simp only [pairSet,Finset.mem_filter,Finset.mem_image,Finset.mem_product,
    xSet,Finset.mem_biUnion,Finset.mem_range,Allowed]
  constructor
  · rintro ⟨⟨⟨x,h⟩,⟨hx,hh⟩,rfl⟩,n⟩
    exact ⟨hx,by simpa using hh,n⟩
  · rintro ⟨hx,hh,n⟩
    exact ⟨⟨(e.1,e.2-e.1),⟨hx,hh⟩,by simp⟩,n⟩

def beforeZ (b : ℕ) := ExplicitCurve.H 0 ExplicitCurve.identity b

structure Prefix (w : k) (d : ℕ) (T : ℕ → Law k) (H R : Law k)
    (δ : ℝ) (M L : ℕ) : Prop where
  pairs : ∀ e ∈ pairSet T H L, RatFunc.C e.1 ∈ opSet w d ∧ RatFunc.C e.2 ∈ opSet w d
  xs : ∀ j < L, ∀ x ∈ (T (j+1)).support, RatFunc.C x ∈ opSet w d
  hs : ∀ h ∈ H.support, RatFunc.C h ∈ opSet w d
  tests : ∀ {n Z}, d ≤ n → AffineAt w n Z → Tests T H Z R δ M L

#print axioms affine_at
#print axioms mem_pairSet
end ConcreteF.RayMatrix

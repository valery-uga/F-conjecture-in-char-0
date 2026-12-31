import GridPitch

/-! Grid tests stay within the depth budget even after the candidates have been specified. -/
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
namespace ConcreteF.Windows.Arch.Dom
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
open NumberField ConcreteF.CRT
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

theorem outer_short (big : primeP ≤ d) (hm : M ≤ d) (hl : L ≤ d)
    (u : Exps d) {z : Pair} (hz : z ∈ outer M (ticks big u) L) :
    Short (gridCap d) z.1 ∧ Short (gridCap d) z.2 := by
  have hd : primeP ≤ meshDepth d := big.trans ((jump 5).grows _)
  have a := primeP_prime.two_le.trans hd
  have b := Within.start a (Nat.le_refl (meshDepth d))
  have sc := scalarWithin hd (Nat.le_refl (meshDepth d))
  have t := (sc.factorial.mul sc).weaken (ticks_spec big u).2.2
  have h := p100 hd
  have lo : d ≤ meshDepth d := (jump 5).grows _
  have f := b.weaken (by omega : 4 ≤ meshDepth d)
  have w := ((b.weaken (hm.trans lo)).add f).mul t
  have v := t.mul (b.weaken (hl.trans lo))
  have cap : E (meshDepth d) + 2 ≤ gridCap d :=
    (Nat.add_le_add le_rfl (by decide : 2 ≤ 4)).trans
      ((width_cost (hd.trans (E.grows _))).2.2.trans
        ((Price.budget (Price.budget (le_refl (jump 5 d)))).trans (jump_order (by decide : 7 ≤ 10) _)))
  have both := grid_short hz (w.pay (by omega)) (v.pay (by omega))
  exact ⟨both.1.mono cap,both.2.mono cap⟩

def left (big : primeP ≤ d) (L : ℕ) (f : Pair → ℝ) :=
  𝔼 u : Exps d, 𝔼 z ∈ inner (ticks big u) L, f z
def right (big : primeP ≤ d) (L M : ℕ) (f : Pair → ℝ) :=
  𝔼 u : Exps d, 𝔼 z ∈ outer M (ticks big u) L, f z

theorem right_nn (big : primeP ≤ d) (L M : ℕ) {f : Pair → ℝ} (nn : ∀ z, 0 ≤ f z) :
    0 ≤ right big L M f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun z _ => nn z

theorem shift_bound (big : primeP ≤ d) (hl : 0 < L) (i : Ax d)
    (le : i.val ≤ M) (below : 1 ≤ (M:ℚ)*i.val)
    (b : Pair) (small : Fits (4*radius L) b) (h1 : Short d b.1) (h2 : Short d b.2)
    {f : Pair → ℝ} (nn : ∀ z, 0 ≤ f z) (one : ∀ z, f z ≤ 1) :
    left big L (f ∘ shiftBy i.val b) ≤ factor M * right big L M f + 1/6 := by
  let g := fun u : Exps d => 𝔼 z ∈ outer M (ticks big u) L, f z
  have eq : right big L M f = 𝔼 u : Exps d, g (inc i u) :=
    (Fintype.expect_equiv (inc i) (fun u => g (inc i u)) g (fun _ => rfl)).symm
  rw [eq,←sat i,Finset.mul_expect,←Finset.expect_add_distrib]
  refine Finset.expect_le_expect ?_
  intro u _
  have n := (ticks_spec big u).2.1
  have m := (ticks_spec big (inc i u)).2.1
  by_cases h : u i = 5
  · rw [flag_true h]
    have gn : 0 ≤ g (inc i u) := Finset.expect_nonneg (fun z _ => nn z)
    exact (Finset.expect_le (inner_ne n hl) (fun z _ => one _)).trans
      (le_add_of_nonneg_left (mul_nonneg (factor_nn _) gn))
  rw [flag_false h,add_zero]
  have e := ticks_step big u i h
  have bound : ticks big (inc i u) ≤ M*ticks big u := by
    have v := mul_le_mul_of_nonneg_left below (Nat.cast_nonneg (ticks big (inc i u)) : (0:ℚ) ≤ _)
    rw [mul_one,mul_left_comm,e] at v
    exact_mod_cast v
  exact one_grid n m hl bound le e b small ⟨hits big _ h1,hits big _ h2⟩ nn

#print axioms shift_bound
end ConcreteF.Windows.Arch.Dom


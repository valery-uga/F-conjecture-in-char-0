import StarsPlan

/-!
# One depth bound covering all steps for the row estimate

Any seed x at least 100 bounds the initial scalar coordinates and
the reciprocal of the requested loss. The support of the given
witness may be chosen independently, within its own expansion.
-/
open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

def seed (x : ℕ) := P (P (P x))
def cap (x : ℕ) := E (seed x)
def tolerance (x : ℕ) := (seed x : ℝ)⁻¹

variable {x n : ℕ} {α : ℝ}

theorem seed_lower (x : ℕ) : x ≤ seed x :=
  (P.grows _).trans ((P.grows _).trans (P.grows _))

theorem tolerance_pos (hx : 100 ≤ x) : 0 < tolerance x :=
  inv_pos.mpr (Nat.cast_pos.mpr ((by omega : 0 < x).trans_le (seed_lower x)))

theorem seed_le_cap (x : ℕ) : seed x ≤ cap x := E.grows _

theorem cost_cube (hx : 100 ≤ x) :
    2*x^2+10 ≤ P x := by
  have h : 100 ≤ x^2 := hx.trans (Nat.le_self_pow (by decide : 2 ≠ 0) x)
  have le := Nat.mul_le_mul_right (x^2) hx
  rw [← pow_succ' x 2, show (2:ℕ)+1 = 3 from rfl] at le
  exact (show 2*x^2+10 ≤ x^3 by omega).trans (Sc.pow_le_P hx (by decide))

theorem card_bound (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))
    (small : n ≤ 8) : n + (2*(Sc.N α)^2 + 1)+1 ≤ P (P x) := by
  have e := Nat.pow_le_pow_left (Sc.n_le ha hx inv) 2
  have z := cost_cube (hx.trans (P.grows _))
  omega

theorem scalar_bound (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ)) :
    x+Sc.N α+3+Sc.N α+9 ≤ seed x := by
  have nx := Sc.n_le ha hx inv
  have xx := P.grows x
  have hi := Nat.mul_le_mul_right (P x) (hx.trans xx)
  rw [← sq] at hi
  have hc := cost_cube (hx.trans xx)
  exact (show x+Sc.N α+3+Sc.N α+9 ≤ P (P x) by omega).trans (P.grows _)

theorem precision (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))
    (hn : n ≤ P (P x)) : tolerance x ≤ Sc.eps α n := by
  have l : x ≤ P (P x) := (P.grows _).trans (P.grows _)
  exact inv_le_of_inv_le₀ (Sc.eps_pos ha n)
    (Sc.eps_inv_le ha (hx.trans l) (inv.trans (Nat.cast_le.mpr l)) hn)

variable {k H J Y : Type*} [Field k] [Fintype H] [Fintype J] [Fintype Y]
    {w : k} {d : ℕ} {o v h : RatFunc k} {r : H → k}
    {W : J → Witness H k} {S : Y → Spot H k}

theorem afford (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))
    (depth : cap x + 3 ≤ d) (hn : Fintype.card H ≤ P (P x))
    (hr : ∀ i, RatFunc.C (r i) ∈ opSet w (x+Sc.N α+3))
    (ho : o ∈ opSet w x) (hv : v ∈ opSet w x) (hh : h ∈ opSet w x)
    (hw : ∀ j, RatFunc.C (W j).t ∈ opSet w x)
    (hs : ∀ y, RatFunc.C (S y).t ∈ opSet w (x+Sc.N α+3+Sc.N α+3))
    (inj : Function.Injective r) (few : Fintype.card J ≤ 8)
    (fib : ∀ i, (Finset.univ.filter fun y => (S y).r = i).card ≤ 2) :
    Inputs w d (seed x) α o v h r W S := by
  have l : x ≤ P (P x) := (P.grows _).trans (P.grows _)
  have li := inv.trans (Nat.cast_le.mpr l)
  have e := scalar_bound ha hx inv
  have h₀ := seed_lower x
  exact ⟨ha,hx.trans h₀,depth,hn.trans (P.grows _),
    Sc.steps_le ha (hx.trans l) li hn, Sc.changes_le ha (hx.trans l) li hn,
    (fun i => opSet_mono w (by omega) (hr i)),
    opSet_mono w h₀ ho, opSet_mono w h₀ hv, opSet_mono w h₀ hh,
    (fun i => opSet_mono _ h₀ (hw i)), (fun i => opSet_mono _ (by omega) (hs i)),
    inj,few,fib⟩

#print axioms afford
#print axioms precision
end ConcreteF.Row

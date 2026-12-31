import RayLawBoundary

/-!
# Multiplicative and additive sets in a characteristic-zero field

An additive set with small boundary under translation by one must be
large. Translating the entire set by a small integer avoids zero, with
no change in the boundary estimates or the number of points.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.RayLaw

variable {k : Type*} [Field k] {u : ℕ}

theorem scales (w : k) (hu : 100 ≤ u) :
    ∃ A : Finset kˣ, A.Nonempty ∧ (∀ a ∈ A, RatFunc.C (a:k) ∈ opSet w (height u)) ∧
      ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w u → 4*u*excess A r ≤ A.card := by
  refine choose w hu (fun a : kˣ => RatFunc.C (a:k)) ?_ ?_ ?_
  · exact RatFunc.C_injective.comp Units.val_injective
  · rw [Units.val_one,map_one]
    exact opSet_one _ _
  intro m a b ha hb
  rw [Units.val_mul,map_mul]
  exact opSet_mul ha hb

theorem multiplicative (w : k) (hu : 100 ≤ u) :
    ∃ A : Finset kˣ, A.Nonempty ∧ (∀ a ∈ A, RatFunc.C (a:k) ∈ opSet w (height u)) ∧
      ∀ r : kˣ, RatFunc.C (r:k) ∈ opSet w u → ∀ f : kˣ → ℝ, (∀ x, |f x| ≤ 1) →
        |(𝔼 a ∈ A, f (r*a)) - (𝔼 a ∈ A, f a)| ≤ (2*(u:ℝ))⁻¹ := by
  obtain ⟨A,hA,dep,b⟩ := scales w hu
  exact ⟨A,hA,dep,fun r hr => move hA (by omega) _ (b r hr)⟩

private theorem nat_depth (w : k) (n : ℕ) : RatFunc.C (n:k) ∈ opSet w n := by
  induction n with
  | zero => rw [Nat.cast_zero,map_zero]; exact opSet_zero _ _
  | succ n ih =>
    rw [Nat.cast_succ,map_add,map_one]
    exact opSet_add ih (opSet_one _ _)

variable [CharZero k]

private theorem many {F : Finset (Multiplicative k)} (hF : F.Nonempty)
    (h : 4*u*excess F (Multiplicative.ofAdd 1) ≤ F.card) :
    4*u ≤ F.card := by
  by_cases hn : 0 < excess F (Multiplicative.ofAdd 1)
  · exact (Nat.le_mul_of_pos_right _ hn).trans h
  have add (x) (hx : x ∈ F) : Multiplicative.ofAdd (1:k) * x ∈ F := by
    by_contra bad
    exact hn (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,bad⟩⟩)
  obtain ⟨x,hx⟩ := hF
  let f := fun n : ℕ => Multiplicative.ofAdd (n:k)*x
  have mem (n : ℕ) : f n ∈ F := by
    induction n with
    | zero => simpa [f] using hx
    | succ n ih =>
      have e : f (n+1) = Multiplicative.ofAdd (1:k)*f n := by
        unfold f
        rw [← mul_assoc,Nat.cast_succ,add_comm]
        rfl
      rw [e]
      exact add _ ih
  have inj : Function.Injective f := fun _ _ e =>
    Nat.cast_injective (R := k) (Multiplicative.ofAdd.injective (mul_right_cancel e))
  have sub : (Finset.range (4*u)).image f ⊆ F := by
    intro y hy
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hy
    exact mem _
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_range] using Finset.card_le_card sub

private theorem offset (F : Finset (Multiplicative k)) :
    ∃ c : ℕ, c ≤ F.card ∧ ∀ x ∈ F, (c:k)+x.toAdd ≠ 0 := by
  by_contra! bad
  let φ := fun n : ℕ => Multiplicative.ofAdd (-(n:k))
  have inj : Function.Injective φ := fun _ _ e =>
    Nat.cast_injective (R := k) (neg_injective (Multiplicative.ofAdd.injective e))
  have sub : (Finset.range (F.card+1)).image φ ⊆ F := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,e⟩ := bad c (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
    have eq : φ c = x := Multiplicative.toAdd.injective (eq_neg_of_add_eq_zero_right e).symm
    exact eq.symm ▸ hx
  have impossible := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at impossible
  omega

theorem translations (w : k) (hu : 100 ≤ u) :
    ∃ B : Finset k, B.Nonempty ∧ 4*u ≤ B.card ∧
      (∀ b ∈ B, b ≠ 0 ∧ RatFunc.C b ∈ opSet w (P (height u)+1)) ∧
      ∀ d : k, RatFunc.C d ∈ opSet w u →
        4*u*(B.filter fun b => d+b ∉ B).card ≤ B.card := by
  let φ := fun x : Multiplicative k => RatFunc.C x.toAdd
  have inj : Function.Injective φ := RatFunc.C_injective.comp Multiplicative.toAdd.injective
  have start : φ 1 ∈ opSet w 0 := by
    change RatFunc.C (0:k) ∈ _
    rw [map_zero]
    exact opSet_zero _ _
  have step {m x y} (hx : φ x ∈ opSet w m) (hy : φ y ∈ opSet w m) :
      φ (x*y) ∈ opSet w (m+1) := by
    change RatFunc.C (x.toAdd + y.toAdd) ∈ _
    rw [map_add]
    exact opSet_add hx hy
  obtain ⟨F,hF,dep,bound⟩ := choose w hu φ inj start step
  have large := many hF (bound (Multiplicative.ofAdd 1)
    (by change RatFunc.C (1:k) ∈ _; rw [map_one]; exact opSet_one _ _))
  have cnt := count (hu.trans (le_height _)) inj dep
  obtain ⟨c,hc,avoid⟩ := offset F
  let v := fun x : Multiplicative k => (c:k)+x.toAdd
  have vi : Function.Injective v := fun _ _ e => Multiplicative.toAdd.injective (add_left_cancel e)
  let B := F.image v
  have card : B.card = F.card := Finset.card_image_of_injective _ vi
  refine ⟨B,hF.image v,card.symm ▸ large,?_,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨avoid _ hx,?_⟩
    unfold v
    rw [map_add]
    exact opSet_add (opSet_mono _ (hc.trans cnt) (nat_depth _ _))
      (opSet_mono _ (P.grows _) (dep x hx))
  intro d hd
  have eq : (B.filter fun b => d+b ∉ B).card = excess F (Multiplicative.ofAdd d) := by
    have changeVar (x : Multiplicative k) : v (Multiplicative.ofAdd d * x) = d+v x := by
      change (c:k)+(d+x.toAdd) = d+(c+x.toAdd)
      rw [add_left_comm]
    have mem (x : Multiplicative k) : v x ∈ B ↔ x ∈ F := by
      constructor
      · intro h
        obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
        exact vi e ▸ hy
      exact Finset.mem_image_of_mem _
    symm
    apply Finset.card_bij (fun x _ => v x)
    · intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(mem x).mpr hx,by rw [← changeVar,mem]; exact he⟩
    · exact fun _ _ _ _ e => vi e
    intro y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [← changeVar,mem] at he
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩,rfl⟩
  rw [eq,card]
  exact bound (Multiplicative.ofAdd d) hd

#print axioms multiplicative
#print axioms translations
end ConcreteF.RayLaw

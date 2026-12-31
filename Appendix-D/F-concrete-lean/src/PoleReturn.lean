import PolePairs

/-!
# Moving a lone pole and the weighted many-poles theorem

The enlarged negative test at the original pole has depth
D+(N+1)(b+8). At every other pole the initial test has depth D.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.ManyPole

variable {k : Type*} [Field k] {w c : k} {b N : ℕ} {s : Fin N → k}
variable {T : Table k} {m : Posn k} {p : Paint} {D u : ℕ} {ρ β : ℝ} {f : T.Point → ℝ}

theorem cancel (T : Table k) (g : Posn k) (x : T.Point) :
    T.act g (T.act g⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply,← T.act_mul,mul_inv_cancel,T.act_one]
  rfl

theorem move_one (hs : ∀ i, RatFunc.C (s i) ∈ opSet w b)
    (dr : near T m w (b+6) f ρ) (i : Fin N) :
    ∃ g : Posn k, rootNorm T (shift T g f - f) ≤ ρ/2 ∧
      ∀ n < N, ∀ x, lone s (tests T m p w c D (b+6)) x →
        miss (rows s (tests T m p w c D (b+6)) n) (moved s (tests T m p w c D (b+6)) n)
          i (T.act g⁻¹ x) := by
  have h1 : RatFunc.C (1:kˣ).val ∈ opSet w (b+6) := by
    rw [Units.val_one,map_one]
    exact opSet_one _ _
  have si : RatFunc.C (s i) ∈ opSet w (b+6) := opSet_mono _ (by omega) (hs i)
  have ni : RatFunc.C (-s i) ∈ opSet w (b+6) := by
    rw [map_neg]
    exact opSet_mono _ (by omega) (opSet_neg (hs i))
  refine ⟨_,dr 1 (s i) h1 si,?_⟩
  intro n lt x h
  obtain ⟨yes,no⟩ := h
  unfold tests at yes no
  rw [depth_more] at yes
  constructor
  · exact clear_mono (depth_mono _ _ lt) (advance h1 si
      (show (1:kˣ).val * (c+0)+s i = c+s i by simp) yes)
  intro j test
  apply no j
  unfold moved tests at test
  rw [depth_more] at test
  have ret := advance h1 ni
    (show (1:kˣ).val * (c+(s j+s i)) + -s i = c+s j by simp [←add_assoc]) test
  rw [back,inv_inv,cancel] at ret
  exact clear_mono (depth_mono _ _ (Nat.zero_le _)) ret

def exceptional (T : Table k) (m : Posn k) (p : Paint) (w c : k) (D b : ℕ)
    (s : Fin N → k) (x : T.Point) :=
  clear T m p w (D+(N+1)*(b+8)) c x ∧ ∀ i, ¬clear T m p w D (c+s i) x

theorem poles (p : Paint) (D : ℕ) (hc : RatFunc.C c ∈ opSet w b)
    (hs : ∀ i, RatFunc.C (s i) ∈ opSet w b) (inj : Function.Injective s)
    (nz : ∀ i, s i ≠ 0) (bp : 0 < β) (b1 : β ≤ 1) (enough : 2 ≤ (N:ℝ)*error β)
    (hf : FiniteVec T f) (norm : rootNorm T f ≤ 1) (dr : near T m w (b+6) f (error β)) :
    weighted T f (exceptional T m p w c D b s) < β := by
  have moves : transports s (tests T m p w c D (b+6)) f (error β) :=
    ⟨fun _ hd _ he de _ ha _ ht neq => move_pair hc hs dr hd he de ha ht neq,move_one hs dr⟩
  have eq : lone s (tests T m p w c D (b+6)) = exceptional T m p w c D b s := by
    funext x
    simp only [lone,tests,depth,exceptional,add_zero,zero_mul]
  rw [← eq]
  exact estimate s _ inj nz bp b1 enough hf norm moves

#print axioms poles
end ConcreteF.ManyPole

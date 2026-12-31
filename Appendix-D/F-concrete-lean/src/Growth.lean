import Std

/-!
Majorants for the finite construction in characteristic zero.

This file verifies the iteration rules for the precise integer appearing in
the example. It works with ordinary nondecreasing inflationary size bounds.
A transformer acts on a bound for a continuation. No large integer has
to be evaluated. The assumptions connecting the records with the geometric
operations are proved on paper, separately from these closure lemmas.
-/

namespace ExplicitCurve

def repeatFn {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => f (repeatFn f n a)

structure Size where
  eval : Nat → Nat
  mono : ∀ {x y}, x ≤ y → eval x ≤ eval y
  grows : ∀ x, x ≤ eval x

instance : CoeFun Size (fun _ => Nat → Nat) := ⟨Size.eval⟩
instance : LE Size := ⟨fun A B => ∀ x, A x ≤ B x⟩

theorem srefl (A : Size) : A ≤ A := fun _ => Nat.le_refl _
theorem strans {A B C : Size} (h : A ≤ B) (g : B ≤ C) : A ≤ C :=
  fun x => Nat.le_trans (h x) (g x)

def identity : Size := ⟨id, fun h => h, fun _ => Nat.le_refl _⟩

def cat (A B : Size) : Size where
  eval x := A (B x)
  mono h := A.mono (B.mono h)
  grows x := Nat.le_trans (B.grows x) (A.grows _)

theorem repeat_size (A B : Size) (h : A ≤ B) {m n x y : Nat}
    (hm : m ≤ n) (hx : x ≤ y) :
    repeatFn A.eval m x ≤ repeatFn B.eval n y := by
  have h0 : repeatFn A.eval m x ≤ repeatFn B.eval m y := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      exact Nat.le_trans (h _) (B.mono (ih (by omega)))
  obtain ⟨l,rfl⟩ := Nat.le.dest hm
  clear hm
  induction l with
  | zero => exact h0
  | succ l ih => exact Nat.le_trans ih (B.grows _)

theorem repeat_size_grows (A : Size) (x n : Nat) :
    x ≤ repeatFn A.eval n x :=
  repeat_size A A (srefl _) (Nat.zero_le n) (Nat.le_refl _)

def P : Size where
  eval x := 2^(2^(2^(x^20)))
  mono h := Nat.pow_le_pow_right (by decide)
              (Nat.pow_le_pow_right (by decide)
                (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h 20)))
  grows x := by
    have h : x ≤ x^20 := by
      cases x with
      | zero => exact Nat.zero_le _
      | succ x =>
        have k := Nat.pow_le_pow_right (Nat.zero_lt_succ x) (show 1 ≤ 20 by decide)
        simpa only [Nat.pow_one] using k
    exact Nat.le_trans h (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem self_power {x y : Nat} (h : x ≤ y) : x^x ≤ y^y := by
  cases y with
  | zero => have : x=0 := by omega
            subst x; exact Nat.le_refl _
  | succ y => exact Nat.le_trans (Nat.pow_le_pow_left h x)
                              (Nat.pow_le_pow_right (Nat.zero_lt_succ y) h)

def E : Size where
  eval x := repeatFn P.eval (x^x) x
  mono h := repeat_size _ _ (srefl _) (self_power h) h
  grows x := repeat_size_grows _ x _

def count (x : Nat) : Nat := E x + 1
theorem count_mono {x y : Nat} (h : x ≤ y) : count x ≤ count y :=
  Nat.succ_le_succ (E.mono h)
theorem count_ge (x : Nat) : x + 1 ≤ count x := Nat.succ_le_succ (E.grows x)
theorem two_le_count (x : Nat) : 2 ≤ count x := by
  cases x with
  | zero =>
    have h : 1 ≤ E 0 := by
      change 1 ≤ repeatFn P.eval (0^0) 0
      simp only [Nat.pow_zero,repeatFn]
      exact Nat.pow_pos (by decide : 0 < 2)
    exact Nat.succ_le_succ h
  | succ x => exact Nat.le_trans (by omega) (count_ge _)

structure Level where
  run : Size → Size
  mono : ∀ {T U : Size}, T ≤ U → run T ≤ run U
  pays : ∀ (T : Size) (x : Nat), repeatFn T.eval (count x) x ≤ run T x

instance : CoeFun Level (fun _ => Size → Size) := ⟨Level.run⟩

theorem pays_call (A : Level) (T : Size) : T ≤ A T := by
  intro x
  have h := repeat_size T T (srefl _) (show 1 ≤ count x from
    Nat.le_trans (by decide) (two_le_count x)) (Nat.le_refl x)
  exact Nat.le_trans h (A.pays T x)

def sandwich (T : Size) := cat E (cat T E)
theorem sandwich_mono {T U : Size} (h : T ≤ U) : sandwich T ≤ sandwich U :=
  fun x => E.mono (h (E x))
theorem sandwich_ge (T : Size) : T ≤ sandwich T :=
  fun x => Nat.le_trans (T.mono (E.grows x)) (E.grows _)

def bottom : Level where
  run T := {
    eval x := repeatFn (sandwich T).eval (count x) x
    mono h := repeat_size _ _ (srefl _) (count_mono h) h
    grows x := repeat_size_grows _ x _ }
  mono h x := repeat_size _ _ (sandwich_mono h) (Nat.le_refl _) (Nat.le_refl x)
  pays T x := repeat_size _ _ (sandwich_ge T) (Nat.le_refl _) (Nat.le_refl x)

theorem repeat_level (A : Level) {T U : Size} (h : T ≤ U) {m n : Nat}
    (h0 : m ≤ n) : repeatFn A.run m T ≤ repeatFn A.run n U := by
  have h1 : repeatFn A.run m T ≤ repeatFn A.run m U := by
    clear h0
    induction m with
    | zero => exact h
    | succ m ih => exact A.mono ih
  obtain ⟨j,rfl⟩ := Nat.le.dest h0
  clear h0
  induction j with
  | zero => exact h1
  | succ j ih => exact strans ih (pays_call A _)

theorem one_step (A : Level) (T : Size) (x : Nat) :
    A T x ≤ repeatFn A.run (count x) T x :=
  repeat_level A (srefl T) (show 1 ≤ count x from
    Nat.le_trans (by decide) (two_le_count x)) x

def next (A : Level) : Level where
  run T := {
    eval x := repeatFn A.run (count x) T x
    mono := by
      intro x y h
      exact Nat.le_trans (repeat_level A (srefl T) (count_mono h) x)
        ((repeatFn A.run (count y) T).mono h)
    grows x := (repeatFn A.run (count x) T).grows x }
  mono h x := repeat_level A h (Nat.le_refl (count x)) x
  pays T x := Nat.le_trans (A.pays T x) (one_step A T x)

def H : Nat → Level
  | 0 => bottom
  | n+1 => next (H n)

theorem levels_mono {a b : Nat} (h : a ≤ b) (T : Size) : H a T ≤ H b T := by
  obtain ⟨j,rfl⟩ := Nat.le.dest h
  clear h
  induction j with
  | zero => exact srefl _
  | succ j ih => exact strans ih (one_step (H (a+j)) T)

/-- A bound permits a continuation at all offers and once again at the end. -/
theorem append_bound (i : Nat) (V : Size) (x : Nat) :
    V (H i V x) ≤ H (i+1) V x := by
  have h1 := pays_call (H i) V (H i V x)
  have h2 := repeat_size (H i V) (H i V) (srefl _) (two_le_count x) (Nat.le_refl x)
  have h3 := (H i).pays (H i V) x
  have h4 := repeat_level (H i) (srefl V) (two_le_count x) x
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

def x0 : Nat := 2^(2^4096)
def B : Nat := H (10^6) identity x0

end ExplicitCurve

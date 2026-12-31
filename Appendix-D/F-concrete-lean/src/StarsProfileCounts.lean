import StarsProfileData
import StarsVariance

/-! # Applying the variance argument to the profile of a single color -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {B H J k D : Type*}

def names (c d e : Fin 4) : Prop :=
  (c = 1 ∨ d = 1 ∨ e = 1) ∧ (c = 2 ∨ d = 2 ∨ e = 2) ∧ (c = 3 ∨ d = 3 ∨ e = 3)

def covers (W : J → Witness H k) (c : Fin 4) : Prop :=
  ∃ j l, (W j).r ≠ (W l).r ∧ names c (W j).c (W l).c

theorem complete {f : H → Fin 4} {i j l : H} {c d e : Fin 4} (n : names c d e)
    (hi : f i = c) (hj : f j = d) (hl : f l = e) : allActive f := by
  have h (u : Fin 4) (t : c = u ∨ d = u ∨ e = u) : ∃ a, f a = u := by
    rcases t with t|t|t
    · exact ⟨i,hi.trans t⟩
    · exact ⟨j,hj.trans t⟩
    · exact ⟨l,hl.trans t⟩
  exact ⟨h 1 n.1,h 2 n.2.1,h 3 n.2.2⟩

variable [Field k] [Fintype H] [Nontrivial H] [Fintype D] [Fintype B]

def onLines (r : H → k) (x : D → k) (X : H → k → B → Fin 4) (μ : B → ℝ) :=
  ∀ u : Config H D, ∀ b, 0 < μ b →
    ¬allActive (fun i => X i (line r x i u) b)

theorem controlled (r : H → k) (hr : Function.Injective r) (x : D → k)
    (X : H → k → B → Fin 4) (μ : B → ℝ) (hn : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
    (q : D → ℝ) (hq : IsLaw q) (W : J → Witness H k) {a e : ℝ}
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (he : 0 ≤ e)
    (small : 100*(Fintype.card H:ℝ)^2*e ≤ 1)
    (good : GoodRests r x X q μ e)
    (lines : onLines r x X μ) (c : Fin 4) (cov : covers W c) :
    Counts μ (profile x X q) W a c := by
  obtain ⟨j,l,ne,nm⟩ := cov
  let i := (W j).r
  let k' := (W l).r
  let d := (W j).c
  let v := (W l).c
  let p := profile x X q
  let L := lineBit r x X
  let Y := fun u b => L d u i b * L v u k' b
  let P := fun b => p i d b * p k' v b
  have hY (u b) : Y u b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (flag_nn _) (flag_nn _),
      mul_le_one₀ (flag_le _) (flag_nn _) (flag_le _)⟩
  have col (u b) (hb : 0 < μ b) (y : 0 < Y u b) (t : H) : L c u t b = 0 := by
    have h : X i (line r x i u) b = d ∧ X k' (line r x k' u) b = v := by
      change 0 < flag (X i (line r x i u) b = d) * flag (X k' (line r x k' u) b = v) at y
      rw [←flag_and] at y
      by_contra g
      rw [flag_false g] at y
      exact lt_irrefl _ y
    exact flag_false (fun et => lines u b hb (complete nm et h.1 h.2))
  intro Q w
  have z (b : B) (q' : 0 < flag (Q b)) : a^2 ≤ P b := by
    have t : Q b := by
      by_contra g
      rw [flag_false g] at q'
      exact lt_irrefl _ q'
    rw [sq]
    exact mul_le_mul (w b t j) (w b t l) ha.1.le (profile_Icc x X q hq _ _ _).1
  exact variance_count μ hn sub _ (iid_law _ hq)
    (fun i => p i c) (L c) (lineBit_binary r x X c) (fun i => profile_Icc x X q hq i c)
    (fun b => flag (Q b)) (fun _ => ⟨flag_nn _,flag_le _⟩)
    ha he small (single_moment r x X q hr hq μ hn good c)
    (pair_moment r x X q hr hq μ hn good c c) Y P hY col z
    (pair_moment r x X q hr hq μ hn good d v i k' ne)

#print axioms controlled
end ConcreteF.Row

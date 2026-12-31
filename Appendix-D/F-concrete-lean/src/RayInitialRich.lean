import RayInitialLoss
import RayInitialTransport
import RayCountEnd

/-!
# The retained event W in Note D, (10)

This is a predicate on actual finite pairs consisting of an expanded
table row and the independently sampled multiplier. It keeps positive
table rows so the pointwise color constraints are available.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayMatrix (Binary)
noncomputable section
namespace ConcreteF.RayInitial
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem Averages.of_controls {J k : Type*} [Field k] [Fintype J]
    {μ : J → ℝ} {H R Q Z : Law k} {X : ℕ → Law k} {E : J → Prop}
    {f : J → k → ℝ} {δ : ℝ} {L : ℕ} {D : Finset k}
    (all : ∀ B : Law k, B.support ⊆ D → Control μ H R Q B E f δ)
    (one : 1 ∈ D) (xs : ∀ i < L, (X (i+1)).support ⊆ D) (zs : Z.support ⊆ D) :
    Averages μ H R Q X Z E f L δ := by
  let B := H.map (fun _ => 1) (fun _ _ => one_ne_zero)
  have o (r) (h : r ∈ B.support) : r = 1 := by
    obtain ⟨_,_,rfl⟩ := (H.map_mem _ _).mp h
    rfl
  refine ⟨(all B ?_).one o,fun i hi => all _ (xs i hi),all _ zs⟩
  intro r hr
  rwa [o r hr]

variable {b t L : ℕ} {I A : Finset Ground} {a a' c c' : Ground}
    {q δ η ω : ℝ} {H R Q Z : Law Ground} {X : ℕ → Law Ground}
    {T : Table Ground} {p : Paint}

abbrev base (T : Table Ground) (b : ℕ) (p : Paint) (A : Finset Ground) :=
  fun j => Euv A 0 1 (p.val ∘ T.χ (T.expand omegaK b) j)

abbrev along (T : Table Ground) (b : ℕ) (p : Paint) (d : Ground) (color : Fin 4) :=
  fun j s => flag (p.val (T.χ (T.expand omegaK b) j (ray d s)) = color)

theorem along_binary (T : Table Ground) (b : ℕ) (p : Paint) (d : Ground) (color : Fin 4)
    (j : T.Rows (T.expand omegaK b)) : Binary (along T b p d color j) := by
  intro s
  unfold along flag
  split <;> simp

abbrev Checks (T : Table Ground) (b : ℕ) (H R Q : Law Ground) (X : ℕ → Law Ground)
    (Z : Law Ground) (p : Paint) (A : Finset Ground) (d : Ground) (color : Fin 4)
    (L : ℕ) (δ : ℝ) :=
  Averages (T.W (T.expand omegaK b)) H R Q X Z (base T b p A) (along T b p d color) L δ

def W (T : Table Ground) (b : ℕ) (H R Q : Law Ground) (X : ℕ → Law Ground)
    (Z : Law Ground) (p : Paint) (I A : Finset Ground) (a a' c c' : Ground)
    (L : ℕ) (δ η : ℝ) (j : Rows T b H) :=
  0 < T.weights j.1.2 ∧ Loaded T b H p I A a a' c c' j ∧
  Excellent R Q X Z (along T b p 0 2 j.1) L δ η j.2.val ∧
  Excellent R Q X Z (along T b p 1 3 j.1) L δ η j.2.val

theorem enter (inc : admitted I A H a c) (j : Rows T b H)
    (h : W T b H R Q X Z p I A a a' c c' L δ η j) :
    0 < T.weights j.1.2 ∧ Euv A 0 1 (read T b H p j) ∧ clearOn I A (read T b H p j) ∧
      RayCount.richRow T H Q p A b η 2 j 0 ∧ RayCount.richRow T H Q p A b η 3 j 1 := by
  have pair := loaded_mem inc j.2 h.2.1
  exact ⟨h.1,pair,h.2.1.2,⟨pair.2.2.1,h.2.2.1.1⟩,⟨pair.2.2.2,h.2.2.2.1⟩⟩

theorem positive_row {j : Rows T b H} (h : 0 < weight T b H j) :
    0 < T.weights j.1.2 := by
  rcases (T.nn j.1.2).eq_or_lt with x|x
  · change 0 < T.weights j.1.2 / _ * H.p j.2 at h
    rw [← x,zero_div,zero_mul] at h
    exact (lt_irrefl _ h).elim
  · exact x

structure Anchors (H R Q : Law Ground) (ω : ℝ) (a a' c c' : Ground) : Prop where
  an : a ≠ 0
  an' : a' ≠ 0
  cn : c ≠ 0
  cn' : c' ≠ 0
  am : Moves H R Q ω a
  am' : Moves H R Q ω a'
  cm : Moves H R Q ω c
  cm' : Moves H R Q ω c'

theorem retain (size : mass (T.W (T.expand omegaK b)) (base T b p A) ≤ 2)
    (inc : admitted I A H a c)
    (budget : Losses η δ ω L) (anchors : Anchors H R Q ω a a' c c')
    (first : Checks T b H R Q X Z p A 0 2 L δ) (last : Checks T b H R Q X Z p A 1 3 L δ)
    (start : q ≤ mass (weight T b H) (Loaded T b H p I A a a' c c')) :
    q-36*η-2*δ ≤ mass (weight T b H) (W T b H R Q X Z p I A a a' c c' L δ η) := by
  have u := one_loss budget (T.W_nn _) size (along_binary T b p 0 2)
    anchors.an anchors.an' anchors.am anchors.am' first
  have v := one_loss budget (T.W_nn _) size (along_binary T b p 1 3)
    anchors.cn anchors.cn' anchors.cm anchors.cm' last
  have n := weight_nn T b H
  have low := start.trans_eq (RayCount.restricted_mass n _).symm
  have loss := (mass_union_le n _ _).trans (add_le_add u v)
  let F := W T b H R Q X Z p I A a a' c c' L δ η
  suffices q ≤ mass (weight T b H) F + (18*η+δ+(18*η+δ)) by
    unfold F at this
    linarith only [this]
  refine low.trans ((mass_mono n ?_).trans ((mass_union_le n F _).trans
    (add_le_add le_rfl loss)))
  rintro j ⟨e,hj⟩
  have pair := loaded_mem inc j.2 e
  have x : along T b p 0 2 j.1 (j.2.val*a) = 1 := flag_true e.1.2.1
  have y : along T b p 0 2 j.1 (j.2.val*a') = 0 :=
    flag_false (fun h => (by decide : (0 : Fin 4) ≠ 2) (e.1.2.2.1.symm.trans h))
  have z : along T b p 1 3 j.1 (j.2.val*c) = 1 := flag_true e.1.2.2.2.1
  have w : along T b p 1 3 j.1 (j.2.val*c') = 0 :=
    flag_false (fun h => (by decide : (0 : Fin 4) ≠ 3) (e.1.2.2.2.2.symm.trans h))
  by_cases u : Excellent R Q X Z (along T b p 0 2 j.1) L δ η j.2.val
  · by_cases v : Excellent R Q X Z (along T b p 1 3 j.1) L δ η j.2.val
    · exact .inl ⟨positive_row hj,e,u,v⟩
    · exact .inr (.inr ⟨pair,z,w,v⟩)
  · exact .inr (.inl ⟨pair,x,y,u⟩)

theorem ten (test : T.tests omegaK b) (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (amp : ∀ s ∈ A, RatFunc.C s ∈ opSet omegaK t) (room : t+2 ≤ b)
    (inc : admitted I A H a c)
    (budget : Losses η δ ω L) (anchors : Anchors H R Q ω a a' c c')
    (first : Checks T b H R Q X Z p A 0 2 L δ) (last : Checks T b H R Q X Z p A 1 3 L δ)
    (start : q ≤ mass (weight T b H) (Loaded T b H p I A a a' c c'))
    (enough : 36*η+2*δ ≤ q/2) :
    q/2 ≤ mass (weight T b H) (W T b H R Q X Z p I A a a' c c' L δ η) ∧
    mass (weight T b H) (W T b H R Q X Z p I A a a' c c' L δ η) ≤ 2 := by
  have z : RatFunc.C (0:Ground) ∈ opSet omegaK t := by rw [map_zero]; exact opSet_zero _ _
  have o : RatFunc.C (1:Ground) ∈ opSet omegaK t := by rw [map_one]; exact opSet_one _ _
  have s := pair_upper T p test size z o amp room
  exact ⟨le_trans (by linarith only [enough]) (retain s inc budget anchors first last start),
    le_trans (mass_mono (weight_nn T b H) fun _ e => e.2.1)
      (loaded_upper T p H test size amp room inc)⟩

#print axioms enter
#print axioms ten
end ConcreteF.RayInitial

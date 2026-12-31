import Residual
import FRDrawJoint

/-!
# Replacing a one-sided exponent box by cyclic arithmetic

For each coordinate the distinction between ordinary multiplication
and the cyclic shift occurs on a fraction exactly 1/(N+2). The same
bound passes to every probability mixture of these shifts. No factor
equal to the number of requested dilation generators occurs.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X Y G : Type}

def Close (t : ℝ) (p q : Law X) :=
  ∀ F : X → ℝ, (∀ x, |F x| ≤ 1) → |p.eval F - q.eval F| ≤ t

theorem close_symm {t : ℝ} {p q : Law X} (h : Close t p q) : Close t q p := by
  intro F hf
  rw [abs_sub_comm]
  exact h F hf

theorem close_mix {t : ℝ} {p q : Y → Law X} (h : ∀ i, Close t (p i) (q i))
    (r : Law Y) : Close t (r.bind p) (r.bind q) := by
  intro F hf
  rw [Law.bind_eval,Law.bind_eval,← Law.sub]
  exact r.abs_le_of (fun i => h i F hf)

theorem near_pointwise [Fintype G] [Nonempty G]
    {t : ℝ} {p q : Profile G X} (h : ∀ i, Close t (p i) (q i)) : Near t p q := by
  intro F hf
  simp_rw [← Law.uniform_eval,← Law.sub]
  exact (Law.uniform G).abs_le_of fun i => h i (F i) (hf i)

theorem Near.symmetric [Fintype G] {t : ℝ} {p q : Profile G X} (h : Near t p q) :
    Near t q p := by
  intro F hf
  rw [abs_sub_comm]
  exact h F hf

theorem Near.trans [Fintype G] {s t u : ℝ} {p q r : Profile G X} (h : Near t p q)
    (h' : Near s q r) (le : t+s ≤ u) : Near u p r := by
  intro F hf
  exact (abs_sub_le _ _ _).trans ((add_le_add (h F hf) (h' F hf)).trans le)

namespace Cyclic
variable {J H : Type} [Fintype J] [DecidableEq J] [CommMonoid H] {N : ℕ}

abbrev Grid (J : Type) (N : ℕ) := J → Multiplicative (Fin (N+2))

def bump (N : ℕ) (i : J) : Grid J N :=
  fun j => if j = i then Multiplicative.ofAdd 1 else 1

def point (M : J → H) (g : Grid J N) := ∏ j, M j ^ (g j).toAdd.val

def edge (i : J) (g : Grid J N) :=
  g i = Multiplicative.ofAdd (Fin.last (N+1))

theorem bump_point (M : J → H) (i : J) (g : Grid J N) (h : ¬edge i g) :
    point M (bump N i * g) = M i * point M g := by
  have val : (g i).toAdd.val < N + 1 := by
    have lt := (g i).toAdd.isLt
    by_contra q
    apply h
    apply Multiplicative.toAdd.injective
    apply Fin.ext
    change (g i).toAdd.val = N+1
    omega
  have e : ((bump N i * g) i).toAdd.val = (g i).toAdd.val + 1 := by
    rw [Pi.mul_apply, bump, if_pos rfl]
    change ((1 : Fin (N+2)) + (g i).toAdd).val = _
    rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  have p (j : J) (ne : j ≠ i) : ((bump N i * g) j) = g j := by
    simp only [Pi.mul_apply,bump,if_neg ne,one_mul]
  unfold point
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),e,pow_succ',mul_assoc]
  refine congrArg (M i * ·) ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => M j ^ (g j).toAdd.val) (Finset.mem_univ i)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by rw [p j (Finset.mem_erase.mp hj).1])

theorem edge_probability (i : J) :
    (𝔼 g : Grid J N, flag (edge i g)) = 1 / ((N:ℝ)+2) := by
  let last := Multiplicative.ofAdd (Fin.last (N+1))
  change (𝔼 g : Grid J N, flag (g i = last)) = _
  rw [expect_coordinate (fun _ : J => Multiplicative (Fin (N+2)))
    (fun _ => inferInstance) i (fun x => flag (x = last))]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_multiplicative,Fintype.card_fin]
  have sum : ∑ x : Multiplicative (Fin (N+2)), flag (x = last) = 1 := by
    rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
    · exact flag_true rfl
    exact fun _ _ ne => flag_false ne
  rw [sum,Nat.cast_add,Nat.cast_ofNat]

def cells (M : J → H) (N : ℕ) (p : H → Law X) : Profile (Grid J N) X :=
  fun g => p (point M g)

theorem near_shift (M : J → H) (i : J) (p : H → Law X) :
    Near (2 / ((N:ℝ)+2)) (rotate (bump N i) (cells M N p))
      (fun g => p (M i * point M g)) := by
  intro F hf
  let Y := fun g => ((rotate (bump N i) (cells M N p) g).eval (F g) -
    (p (M i * point M g)).eval (F g))
  have le (g : Grid J N) : |Y g| ≤ 2*flag (edge i g) := by
    by_cases he : edge i g
    · rw [flag_true he,mul_one]
      refine (abs_sub _ _).trans ?_
      exact (add_le_add (Law.abs_le_of _ (hf g)) (Law.abs_le_of _ (hf g))).trans_eq (by norm_num)
    simp only [Y,rotate,cells,bump_point M i g he,sub_self,abs_zero,flag_false he,mul_zero,le_refl]
  rw [←Finset.expect_sub_distrib]
  change |𝔼 g, Y g| ≤ _
  have a := (Law.uniform (Grid J N)).abs_le Y
  rw [Law.uniform_eval,Law.uniform_eval] at a
  refine a.trans ((expect_mono le).trans_eq ?_)
  rw [← Finset.mul_expect,edge_probability]
  ring

theorem near_refine (M : J → H) (p q : H → Law X) (a : Law J)
    {t : ℝ} (wide : 1 ≤ ((N:ℝ)+2)*t)
    (h : ∀ g : Grid J N, Close (2*t) (p (point M g))
      (a.bind (fun i => q (M i * point M g)))) :
    Near (4*t) (cells M N p) (smooth (a.map (bump N)) (cells M N q)) := by
  have n₁ : Near (2*t) (cells M N p) (fun g => a.bind (fun i => q (M i * point M g))) :=
    near_pointwise h
  have n₂ := Near.blend_right (fun i => (near_shift (N := N) M i q).symmetric) a
  have ne : 2/((N:ℝ)+2) ≤ 2*t :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have s := n₁.trans n₂ (show 2*t + 2/((N:ℝ)+2) ≤ 4*t by linarith)
  intro F hf
  have u := s F hf
  simp only [blendLaw_eval,rotate] at u
  simp only [smooth_eval,Law.map_eval]
  exact u

end Cyclic

#print axioms Cyclic.edge_probability
#print axioms Cyclic.near_shift
#print axioms Cyclic.near_refine
end ConcreteF.TriEnergy.Residual

end


/-!
# From scalar laws along the exponent box to the arithmetic estimate

Boundary error in the finite exponent coordinates is charged only once.
The geometric assumptions involve a single exponent and admit arbitrary
finite mixtures with the same weights for all values of that exponent.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Cyclic

variable {k J H A K : Type} [Field k] [Fintype J] [DecidableEq J] [CommMonoid H]
     {M : J → H} {N : ℕ} {t : ℝ}

def Refinement (M : J → H) (N : ℕ) (t : ℝ) (p q : Profile H k) :=
  ∃ a : Law J, ∀ g : Grid J N, Close (2*t) (p (point M g))
      (a.bind (fun i => q (M i * point M g)))

def Stable (M : J → H) (N : ℕ) (t : ℝ) (S : Finset kˣ)
    (U Z : Profile H k) :=
  ∀ x : ↥S, ∃ i, ∀ g : Grid J N,
    Close (2*t) (U (M i * point M g)) ((U (point M g)).map (fun a => x.val.val*a)) ∧
    Close (2*t) (Z (point M g)) (Z (M i * point M g))

theorem local_round (wide : 1 ≤ ((N:ℝ)+2)*t) {U V Z : Profile H k} {S : Finset kˣ}
    (first : Refinement M N t U V) (second : Refinement M N t Z V)
    (stable : Stable M N t S U Z) :
    Local t S (cells M N U) (cells M N V) (cells M N Z) := by
  obtain ⟨a,ha⟩ := first
  obtain ⟨b,hb⟩ := second
  choose i e using stable
  have price : 2/((N:ℝ)+2) ≤ 2*t :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [wide])
  refine ⟨⟨a.map (bump N),near_refine M U V a wide ha⟩,
    ⟨b.map (bump N),near_refine M Z V b wide hb⟩,fun x => bump N (i x),?_,?_⟩
  · intro x
    apply (near_shift M (i x) U).trans (s := 2*t) _ (by linarith only [price])
    exact near_pointwise (fun g => (e x g).1)
  intro x
  apply Near.symmetric
  apply (near_shift M (i x) Z).trans (s := 2*t) _ (by linarith only [price])
  exact near_pointwise (fun g => close_symm (e x g).2)

variable {z : k} {e : ℕ} {P : ScalarLaw z e t → Prop}
    {pairs : Finset (k × k)} [Fintype K] [Nonempty K] {S : K → Finset kˣ}

structure Trial (M : J → H) (N : ℕ) (U V : Profile H k) (S : K → Finset kˣ)
    (pairs : Finset (k × k)) (P : ScalarLaw z e t → Prop) where
  first : Refinement M N t U V
  outer : Law A
  draw : A → Grid J N → k
  q : Grid J N → ScalarLaw z e t
  allowed : ∀ g, P (q g)
  coupled : Coupled q outer draw
  parts : k × k → A → A → K → Profile H k
  rounded : ∀ b ∈ pairs, ∀ x y g,
    Close (4*t) (shifted q b (draw x) (draw y) g)
      ((Law.uniform K).bind (fun j => parts b x y j (point M g)))
  second : ∀ b ∈ pairs, ∀ x y j, Refinement M N t (parts b x y j) V
  stable : ∀ b ∈ pairs, ∀ x y, ∃ exc : Finset K, exc.card ≤ 2 ∧
    ∀ i, i ∉ exc → Stable M N t (S i) U (parts b x y i)

def Trial.toRound {U V : Profile H k} (a : Trial (A := A) M N U V S pairs P)
    (wide : 1 ≤ ((N:ℝ)+2)*t) :
    Round (A := A) (cells M N U) (cells M N V) S pairs P where
  outer := a.outer
  draw := a.draw
  q := a.q
  allowed := a.allowed
  coupled := a.coupled
  components b x y j := cells M N (a.parts b x y j)
  rounding b hb x y := near_pointwise (a.rounded b hb x y)
  good := by
    intro b hb x y
    obtain ⟨exc,small,h⟩ := a.stable b hb x y
    exact ⟨exc,small,fun i hi => local_round wide a.first (a.second b hb x y i) (h i hi)⟩

variable {L I : Type} [Fintype I] {o : Offer kˣ L}

/-- The geometric scalar-law inputs to one internal node. -/
structure Plan (M : J → H) (N : ℕ) (K A : Type) [Fintype K] [Nonempty K]
    (o : Offer kˣ L) (pairs : Finset (k × k)) (P : ScalarLaw z e t → Prop) where
  wide : 1 ≤ ((N:ℝ)+2)*t
  rounds : ℕ
  enough : 1 < (rounds:ℝ)*t
  count : 2 ≤ (Fintype.card K:ℝ)*t
  rho : ℕ → Profile H k
  call : ℕ → K → L
  data : ∀ j, j < rounds → Trial (A := A) M N (rho j) (rho (j+1))
    (fun i => o.lists (call j i)) pairs P

def Plan.scheme (a : Plan M N K A o pairs P) :
    Scheme (Grid J N) K A o pairs P where
  rounds := a.rounds
  enough := a.enough
  count := a.count
  rho j := cells M N (a.rho j)
  call := a.call
  data j hj := (a.data j hj).toRound a.wide

theorem Plan.experiment (a : Plan M N K A o pairs P)
    (T : Table k) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m c l u : I → k)
    (hp : ∀ i, (l i,u i) ∈ pairs) {d : ℝ} (hd : (pairs.card:ℝ) ≤ d)
    (ht : 0 < t) :
    Experiment T w m c l u o d P :=
  a.scheme.experiment T w hw m c l u hp hd ht

#print axioms Trial.toRound
#print axioms Plan.experiment
end ConcreteF.TriEnergy.Residual.Cyclic

import LocalEightArray
import FRAvg

/-!
# Simultaneous sampling in a finite family of quotient rings

The global sample depends on all the local samples at once. On each
row the sum of the local weights is bounded by the weight of that row,
as holds on disjoint assigned events. No factor equal to the number
of quotient rings or to the cardinality of a quotient is used.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final

variable {I V : Type*} [Fintype I] [Fintype V] {wt : I → ℝ} {W : V → I → ℝ}

/-- Suitable for any family of restricted weights, including disjoint pieces. -/
theorem sum_under (h : ∀ i, ∑ v, W v i ≤ wt i) (P : I → Prop) :
    (∑ v, mass (W v) P) ≤ mass wt P := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h i) (flag_nn _)

/-- Upper bounds at each quotient with their sum controlled. The local maxima
can be selected independently because the premise allows any tuple of samples. -/
theorem separate_caps {B : V → Type*} [∀ v, Fintype (B v)] [∀ v, Nonempty (B v)]
    (f : ∀ v, B v → ℝ) (hn : ∀ v b, 0 ≤ f v b) {C : ℝ}
    (h : ∀ b : ∀ v, B v, ∑ v, f v (b v) ≤ C) :
    ∃ T : V → ℝ, (∀ v, 0 ≤ T v) ∧ (∑ v, T v ≤ C) ∧ ∀ v b, f v b ≤ T v := by
  have pick (v : V) : ∃ b, ∀ j, f v j ≤ f v b := by
    obtain ⟨b,_,best⟩ := Finset.exists_max_image Finset.univ (f v) Finset.univ_nonempty
    exact ⟨b, fun j => best j (Finset.mem_univ _)⟩
  choose b hb using pick
  exact ⟨fun v => f v (b v),fun v => hn v _,h b,hb⟩

variable {O k : Type*} [CommRing O] [Field k]
    {R : V → Type*} [∀ v, CommRing (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)}
    {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

/-- Input to the transfer of the sampling estimates. G chooses simultaneous
scalar lifts and L v is the single-place choice used for coloring. -/
structure Joint (G : QuotientLift O k (∀ v, R v))
    (L : ∀ v, QuotientLift O k (R v)) (w : k) (d : ℕ)
    (S : Finset (RatFunc k)) (wt : I → ℝ) (χ : I → RatFunc k → Fin 4)
    (W : V → I → ℝ) (e : V → ℝ) : Prop where
  same : ∀ v, (L v).emb = G.emb
  red : ∀ v x, (L v).red x = G.red x v
  global_small : G.SmallLifts w d
  local_small : ∀ v, (L v).SmallLifts w d
  law : ArrayLaw S wt χ
  size : opSet w (d+7) ⊆ S
  nonneg : ∀ i, 0 ≤ wt i
  pieces : ∀ v i, 0 ≤ W v i
  under : ∀ i, ∑ v, W v i ≤ wt i
  move : ∀ v, (L v).Movement w (d+5) (W v) χ (e v)

def together (G : QuotientLift O k (∀ v, R v)) (x : ∀ v, Pt (R v)) : Pt O :=
  G.up (fun v => (x v).1,fun v => (x v).2)

namespace Joint
variable (j : Joint G L w d S wt χ W e)
include j

theorem lift_small (x : ∀ v, Pt (R v)) : G.Small w d (together G x) :=
  j.global_small.up _

theorem lift_down (x : ∀ v, Pt (R v)) (v : V) :
    (L v).down (together G x) = x v := by
  simp only [QuotientLift.down,together,QuotientLift.up,j.red,G.sec]

theorem lift_scalar (s : ∀ v, R v) (v : V) :
    (L v).red (G.lift s) = s v := by
  rw [j.red,G.sec]

theorem mem_read {x : Pt O} (h : G.Small w (d+5) x) : G.read x ∈ S :=
  j.size h.read

theorem local_move {x : Pt O} (hx : G.Small w (d+5) x) (v : V) :
    mass (W v) (fun i => χ i ((L v).label ((L v).down x)) ≠ χ i (G.read x)) ≤ e v := by
  have a : (L v).Small w (d+5) x := by
    simpa only [QuotientLift.Small,j.same] using hx
  have b : (L v).read x = G.read x := by simp only [QuotientLift.read,j.same]
  rw [← b]
  exact j.move v _ a

variable {J : Type*} [Fintype J]

/-- Compare an arbitrary family of local lists with one global list. -/
theorem transfer (x : ∀ v, J → Pt (R v)) (y : J → Pt O)
    (hy : ∀ a, G.Small w (d+5) (y a)) (matchPts : ∀ v a, (L v).down (y a) = x v a)
    {C : ℝ} (base : mass wt (fun i => allActive (χ i ∘ G.read ∘ y)) ≤ C) :
    (∑ v, mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x v))) ≤
        C + (Fintype.card J : ℝ) * ∑ v, e v := by
  let P := fun i => allActive (χ i ∘ G.read ∘ y)
  have one (v : V) : mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x v)) ≤
        mass (W v) P + (Fintype.card J : ℝ) * e v := by
    let D := fun a i => χ i ((L v).label (x v a)) ≠ χ i (G.read (y a))
    have charges (a : J) : mass (W v) (D a) ≤ e v := by
      have t := j.local_move (hy a) v
      rw [matchPts v a] at t
      exact t
    refine move_mass (j.pieces v) (Q := P) ?_ charges
    intro i _ hp
    by_cases h : ∃ a, D a i
    · exact Or.inr h
    left
    have eq : (L v).colors (χ i) ∘ x v = χ i ∘ G.read ∘ y :=
      funext fun a => by_contradiction (fun ne => h ⟨a,ne⟩)
    rw [eq] at hp
    exact hp
  refine (Finset.sum_le_sum (fun v _ => one v)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add ((sum_under j.under P).trans base) le_rfl

theorem plane_transfer (x : ∀ v, J → Pt (R v)) {C : ℝ}
    (h : ∀ f : J → RatFunc k, (∀ a, f a ∈ S) → inPlane f →
      mass wt (fun i => allActive (χ i ∘ f)) ≤ C) :
    (∑ v, mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x v))) ≤
      C + (Fintype.card J : ℝ) * ∑ v, e v := by
  let y := fun a => together G (fun v => x v a)
  have small (a : J) : G.Small w (d+5) (y a) := (j.lift_small _).mono (by omega)
  apply j.transfer x y small (fun v _ => j.lift_down _ v)
  apply h (G.read ∘ y) (fun a => j.mem_read (small a))
  exact ⟨0,1,one_ne_zero,fun a => ⟨_,G.read_section (y a),by simp⟩⟩

theorem triple (x : ∀ v, Fin 3 → Pt (R v)) :
    (∑ v, mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x v))) ≤
      1 + 3 * ∑ v, e v := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    j.plane_transfer x (C := 1) (fun f hf pl => j.law.triple j.nonneg f hf pl (by simp))

theorem plane (n : ℕ) (x : ∀ v, Fin n → Pt (R v)) :
    (∑ v, mass (W v) (fun i => allActive ((L v).colors (χ i) ∘ x v))) ≤
      (n : ℝ)^2 / 2 + (n : ℝ) * ∑ v, e v := by
  simpa only [Fintype.card_fin] using j.plane_transfer x (j.law.plane j.nonneg)

/-- Lift the center, direction and scalar parameters before forming the
list, so the line incidence is an exact equality over k. -/
theorem line (n : ℕ) (x u : ∀ v, Pt (R v)) (s : ∀ v, Fin n → R v)
    (z : ∀ v, Pt (R v)) :
    (∑ v, mass (W v) (fun i => allActive (fun a : Option (Fin n) =>
       (L v).colors (χ i) (a.elim (z v) (fun b => linePt (x v) (u v) (s v b)))))) ≤
      (n : ℝ) + ((n : ℝ)+1) * ∑ v, e v := by
  let t := fun v (a : Option (Fin n)) => a.elim (z v) (fun b => linePt (x v) (u v) (s v b))
  let a0 := together G x
  let a1 := together G u
  let z0 := together G z
  let Y := fun b => linePt a0 a1 (G.lift (fun v => s v b))
  let y := fun a : Option (Fin n) => a.elim z0 Y
  have hs (b : Fin n) : G.Small w (d+5) (Y b) :=
    ((j.lift_small x).line (j.lift_small u) (j.global_small (fun v => s v b))).mono (by omega)
  have hz : G.Small w (d+5) z0 := (j.lift_small z).mono (by omega)
  have hy (a : Option (Fin n)) : G.Small w (d+5) (y a) := by
    cases a with
    | none => exact hz
    | some b => exact hs b
  have hmatch (v : V) (a : Option (Fin n)) : (L v).down (y a) = t v a := by
    cases a with
    | none => exact j.lift_down _ _
    | some b => simp only [t,y,Option.elim_some,Y,a0,a1,QuotientLift.down_line,
        j.lift_down,j.lift_scalar]
  have hbase := j.law.line j.nonneg (G.read ∘ Y) (z := G.read z0)
    (o := G.read a0) (u := G.read a1) (fun b => j.mem_read (hs b)) (j.mem_read hz)
    (fun b => ⟨_,G.read_line _ _ _⟩) (fun b => G.read_section _) (G.read_section _)
  have eq : (fun i => allActive (fun a : Option (Fin n) =>
      χ i (a.elim (G.read z0) (G.read ∘ Y)))) =
      (fun i => allActive (χ i ∘ G.read ∘ y)) := by
    funext i
    apply congrArg allActive
    funext b
    cases b <;> rfl
  rw [eq] at hbase
  simpa only [t,Function.comp_def,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
    j.transfer t y hy hmatch hbase

end Joint

#print axioms Joint.transfer
#print axioms Joint.triple
#print axioms Joint.plane
#print axioms Joint.line
#print axioms separate_caps
end ConcreteF.Final

import LocalEightLift

/-!
# Transfer of the forbidden pattern to one finite quotient

All computations of incidences use the actual section labels in the field.
Only the comparison of observed colors uses the finite quotient. In
particular, no section of the reduction homomorphism respecting products is
required. Degenerate triples of scalar parameters require no extra choices:
the eight prescribed colors themselves rule out all harmful coincidences.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final

section Compare
variable {I J : Type*} [Fintype I] [Fintype J] {wt : I → ℝ}
    {P Q : I → Prop} {D : J → I → Prop} {e : ℝ}

/-- At most one application of each discrepancy bound per list index. -/
theorem move_mass (hw : ∀ i, 0 ≤ wt i)
    (h : ∀ i, 0 < wt i → P i → Q i ∨ ∃ j, D j i)
    (charges : ∀ j, mass wt (D j) ≤ e) :
    mass wt P ≤ mass wt Q + (Fintype.card J : ℝ) * e := by
  have a (i : I) :
      wt i * flag (P i) ≤ wt i * flag (Q i) + ∑ j, wt i * flag (D j i) := by
    rw [← Finset.mul_sum, ← mul_add]
    rcases (hw i).eq_or_lt with zero|pos
    · simp [← zero]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have q : 0 ≤ ∑ j, flag (D j i) := Finset.sum_nonneg fun _ _ => flag_nn _
    by_cases p : P i
    · rcases h i pos p with t|⟨j,g⟩
      · rw [flag_true p,flag_true t]; exact le_add_of_nonneg_right q
      · have hh : flag (D j i) ≤ ∑ j, flag (D j i) :=
          Finset.single_le_sum (f := fun j => flag (D j i))
            (fun _ _ => flag_nn _) (Finset.mem_univ j)
        rw [flag_true p]
        rw [flag_true g] at hh
        exact hh.trans (le_add_of_nonneg_left (flag_nn _))
    · rw [flag_false p]
      exact add_nonneg (flag_nn _) q
  unfold mass
  apply (Finset.sum_le_sum (fun i _ => a i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => wt i * flag (D j i))]
  apply add_le_add le_rfl
  simpa [mass] using (Finset.sum_le_sum (s := Finset.univ) (f := fun j => mass wt (D j))
    (g := fun _ => e) (fun j _ => charges j))

end Compare

/-- Ordered list of the eight points used in the finite-ring calculation. -/
def eightPts {R : Type*} [CommRing R] (x U V : Pt R) (l m r : R) : Fin 8 → Pt R :=
  ![x, linePt x U l, linePt x U m, linePt x U r,
      linePt x V (1-l), linePt x V (1-m), linePt x V (1-r),
      x + (l*m) • U + ((1-l)*(1-m)) • V]

namespace QuotientLift
variable {O k R I : Type*} [CommRing O] [Field k] [CommRing R]
  (L : QuotientLift O k R) {w : k} {d : ℕ}

def colors (χ : RatFunc k → Fin 4) : Coloring R := χ ∘ L.label

/-- The transferred term is estimated against the reading at this place's
chosen representative, for every small lift of that representative. -/
def Movement [Fintype I] (w : k) (d : ℕ) (wt : I → ℝ)
    (χ : I → RatFunc k → Fin 4) (e : ℝ) : Prop :=
  ∀ y : Pt O, L.Small w d y →
    mass wt (fun i => χ i (L.label (L.down y)) ≠ χ i (L.read y)) ≤ e

variable {L}

theorem SmallLifts.eightPts (h : L.SmallLifts w d)
    (x U V : Pt R) (l m r : R) (j : Fin 8) :
    L.Small w (d+5) (eightPts (L.up x) (L.up U) (L.up V)
      (L.lift l) (L.lift m) (L.lift r) j) := by
  have a (s : R) : RatFunc.C (L.emb (1-L.lift s)) ∈ opSet w (d+1) := by
    rw [map_sub,map_one,map_sub,map_one]
    exact opSet_sub (opSet_one _ _) (h s)
  have b (s : R) : L.Small w (d+5) (linePt (L.up x) (L.up U) (L.lift s)) :=
    ((h.up x).line (h.up U) (h s)).mono (by omega)
  have c (s : R) : L.Small w (d+5) (linePt (L.up x) (L.up V) (1-L.lift s)) :=
    (((h.up x).mono (Nat.le_succ _)).line
      ((h.up V).mono (Nat.le_succ _)) (a s)).mono (by omega)
  have p : RatFunc.C (L.emb (L.lift l * L.lift m)) ∈ opSet w (d+1) := by
    rw [map_mul,map_mul]
    exact opSet_mul (h _) (h _)
  have q : RatFunc.C (L.emb ((1-L.lift l)*(1-L.lift m))) ∈ opSet w (d+2) := by
    rw [map_mul,map_mul]
    exact opSet_mul (a _) (a _)
  have last := (((h.up x).mono (show d ≤ d+2 by omega)).add
    (((h.up U).mono (Nat.le_succ _)).mul p)).add
    (((h.up V).mono (show d ≤ d+2 by omega)).mul q)
  fin_cases j
  · exact (h.up x).mono (by omega)
  · exact b l
  · exact b m
  · exact b r
  · exact c l
  · exact c m
  · exact c r
  · exact last.mono (by omega)

private theorem agrees_star {χ : RatFunc k → Fin 4} {x U V : Pt R} {l m r : R}
    (hs : star (L.colors χ) x U V l m r)
    (agree : ∀ j,
      let y := eightPts (L.up x) (L.up U) (L.up V) (L.lift l) (L.lift m) (L.lift r) j
      χ (L.label (L.down y)) = χ (L.read y)) :
    eight χ (L.label x) (L.label U) (L.label V)
      (L.emb (L.lift l)) (L.emb (L.lift m)) (L.emb (L.lift r)) := by
  let Ag := fun y => χ (L.label (L.down y)) = χ (L.read y)
  have e0 : Ag (L.up x) := agree 0
  have e1 : Ag (linePt (L.up x) (L.up U) (L.lift l)) := agree 1
  have e2 : Ag (linePt (L.up x) (L.up U) (L.lift m)) := agree 2
  have e3 : Ag (linePt (L.up x) (L.up U) (L.lift r)) := agree 3
  have e4 : Ag (linePt (L.up x) (L.up V) (1-L.lift l)) := agree 4
  have e5 : Ag (linePt (L.up x) (L.up V) (1-L.lift m)) := agree 5
  have e6 : Ag (linePt (L.up x) (L.up V) (1-L.lift r)) := agree 6
  have e7 : Ag (L.up x + (L.lift l * L.lift m) • L.up U +
    ((1-L.lift l)*(1-L.lift m)) • L.up V) := agree 7
  simp only [Ag,down_line,down_add,down_mul,down_up,
    read_line,read_add,read_mul,map_one,map_sub,map_mul,L.sec] at e0 e1 e2 e3 e4 e5 e6 e7
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hs
  simp only [colors,Function.comp_apply] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold eight label
  rw [← add_assoc,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7]
  exact ⟨h0,h1,h4,h2,h5,h3,h6,h7⟩

/-- Colored coincidences cannot force a degenerate invocation of the
eight-reading rule. This argument works even for arbitrary lifts. -/
private theorem eight_ne {χ : RatFunc k → Fin 4} {o u v : RatFunc k} {l m r : k}
    (e : eight χ o u v l m r) :
    l ≠ 0 ∧ l ≠ 1 ∧ m ≠ 0 ∧ m ≠ 1 ∧ l ≠ m ∧ r ≠ 1 := by
  obtain ⟨h0,h1,h2,h3,h4,_,h6,_⟩ := e
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl; simp [h0] at h1
  · rintro rfl; simp [h0] at h2
  · rintro rfl; simp [h0] at h3
  · rintro rfl; simp [h0] at h4
  · rintro rfl; simp [h1] at h3
  · rintro rfl; simp [h0] at h6

theorem star_bound [Nontrivial R] [Fintype I]
    (hl : L.SmallLifts w d) {wt : I → ℝ} (hw : ∀ i, 0 ≤ wt i)
    {χ : I → RatFunc k → Fin 4} {e : ℝ} (move : L.Movement w (d+5) wt χ e)
    (ex : ∀ i, 0 < wt i → ExcludesOn (opSet w (d+2)) (χ i)) (p : Paint)
    (x U V : Pt R) (hb : basis U V) (l m r : R) :
    mass wt (fun i => star (p.val ∘ L.colors (χ i)) x U V l m r) ≤ 8*e := by
  let y := eightPts (L.up x) (L.up U) (L.up V) (L.lift l) (L.lift m) (L.lift r)
  let D := fun j i => χ i (L.label (L.down (y j))) ≠ χ i (L.read (y j))
  have charges (j : Fin 8) : mass wt (D j) ≤ e :=
    move (y j) (hl.eightPts x U V l m r j)
  have h : ∀ i, 0 < wt i → star (p.val ∘ L.colors (χ i)) x U V l m r →
      False ∨ ∃ j, D j i := by
    intro i hi hi'
    right
    by_contra! fail
    have ag : ∀ j, (p.val ∘ χ i) (L.label (L.down (y j))) = (p.val ∘ χ i) (L.read (y j)) :=
      fun j => congrArg p.val (not_not.mp (fail j))
    have bad := agrees_star (L := L) (χ := p.val ∘ χ i)
      (x := x) (U := U) (V := V) (l := l) (m := m) (r := r) hi' ag
    obtain ⟨l0,l1,m0,m1,lm,r1⟩ := eight_ne bad
    have rise (s : R) : RatFunc.C (L.emb (L.lift s)) ∈ opSet w (d+2) :=
      opSet_mono _ (by omega : d ≤ d+2) (hl s)
    exact (ex i hi).linear (hl.label _) (hl.label _) (hl.label _) (rise l) (rise m)
      (rise r) (L.read_section _) (L.read_section _) (L.read_basis hb) l0 l1 m0 m1 lm r1 p bad
  have q := move_mass hw (Q := fun _ => False) h charges
  simpa [mass,flag] using q

end QuotientLift
#print axioms move_mass
#print axioms QuotientLift.star_bound
end ConcreteF.Final

import ChildPlane

/-!
# Second representatives for every vertex of the supporting triangle

The two-ray estimate does not require a side certificate. In particular
it applies before the confined case has been resolved. A single list
of coefficient points suffices for all three vertices and all colors.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions
open ConcreteF.SecondChart (sec Good Bdd)
open ConcreteF.MoveVertex (repeats)
open ExplicitCurve (P)
noncomputable section
namespace ConcreteF.Windows.Support
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP
variable {T : Table Ground} {x y z : Pt Ground} {u D : ℕ}

def uniqueAt (D : ℕ) (x : Pt Ground) (χ : RatFunc Ground → Fin 4) :=
  ∀ r ∈ points D, r ≠ x → χ (sec r) ≠ χ (sec x)

def missed (T : Table Ground) (x y z : Pt Ground) (D : ℕ) (i : T.Active) :=
  seen {sec x,sec y,sec z} (T.colors i) ∧ uniqueAt D x (T.colors i)

theorem named_copy (core : Core T) (big : primeP ≤ u) (later : jump 28 u ≤ D)
    (paid : D ≤ actionDepth) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y)
    (hz : Bdd omegaK u z) (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (p : Paint) :
    mass T.wt (Two.one T 1 u (jump 28 u)
      (p,⟨x,(mem_points x).mpr hx⟩,⟨y,(mem_points y).mpr hy⟩,⟨z,(mem_points z).mpr hz⟩))
        ≤ (u:ℝ)⁻¹ := by
  have lo := Regular.p100 big
  have s := (jump_order (by decide : 27 ≤ 28) u).trans (later.trans paid)
  have h := Two.ray_input core lo (small.one _ _) le_rfl ((jump 1).grows u) s
  let X : ↥(points u) := ⟨x,(mem_points _).mpr hx⟩
  let Y : ↥(points u) := ⟨y,(mem_points _).mpr hy⟩
  let Z : ↥(points u) := ⟨z,(mem_points _).mpr hz⟩
  have fit := (RayInitial.unit_chart lo).trans ((RayInitial.unit_price lo).trans (P_le_jump 28 _))
  have sub := MoveVertex.candidates_depth hx hy hz (P:=fun _ => points (jump 28 u))
    (N:=repeats u) (b:=jump 28 u) (by omega) (fun _ _ _ hp => (mem_points _).mp hp)
  have up := MoveVertex.second_point T core.tests core.expand hx hy hz (small.one omegaK u)
    (fit.trans (later.trans paid)) (by omega) (Two.named p) xy xz (h p X Y Z xy xz)
  refine le_trans (mass_mono T.wt_nn ?_) up.le
  intro i w
  exact ⟨w.2.2.1,w.2.2.2.mono (fun r hr => (mem_points _).mpr (sub _ hr))⟩

theorem one_copy (core : Core T) (big : primeP ≤ u) (later : jump 28 u ≤ D)
    (paid : D ≤ actionDepth) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y)
    (hz : Bdd omegaK u z) (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) :
    mass T.wt (missed T x y z D) ≤ 6*(u:ℝ)⁻¹ := by
  let X : ↥(points u) := ⟨x,(mem_points _).mpr hx⟩
  let Y : ↥(points u) := ⟨y,(mem_points _).mpr hy⟩
  let Z : ↥(points u) := ⟨z,(mem_points _).mpr hz⟩
  let F := fun p : Paint => Two.one T 1 u (jump 28 u) (p,X,Y,Z)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn F).trans ?_)
  · rintro i ⟨s,no⟩
    have e := SecondChart.seen_three.mp s
    have tri : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
        TriEnergy.tricolor a b c := by decide +kernel
    obtain ⟨p,ca,cb,cc⟩ := Row.star_repaint _ _ _ (tri _ _ _ e)
    have left := p.val.eq_symm_apply.mpr ca
    exact ⟨p,xy,xz,⟨left,p.val.eq_symm_apply.mpr cb,p.val.eq_symm_apply.mpr cc⟩,
      fun r hr ne cr => no r (points_mono later hr) ne (cr.trans left.symm)⟩
  refine (Finset.sum_le_sum (fun p _ =>
    named_copy core big later paid hx hy hz xy xz p)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Blocks.paint_card_le) (by positivity)

private theorem rotate_seen {k : Type*} {a b c : k} {χ : k → Fin 4}
    (h : seen {a,b,c} χ) : seen {c,a,b} χ := by
  rw [show ({c,a,b} : Finset k) = {a,b,c} by ext; simp; tauto]
  exact h

theorem copies (core : Core T) (big : primeP ≤ u) (later : jump 28 u ≤ D)
    (paid : D ≤ actionDepth) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y)
    (hz : Bdd omegaK u z) (h : Good x y z) :
    mass T.wt (fun i => seen {sec x,sec y,sec z} (T.colors i) ∧
      (uniqueAt D x (T.colors i) ∨ uniqueAt D y (T.colors i) ∨ uniqueAt D z (T.colors i))) ≤
      18 * (u:ℝ)⁻¹ := by
  have a := one_copy core big later paid hx hy hz h.xy h.xz
  have b := one_copy core big later paid hy hx hz h.xy.symm h.zy.symm
  have c := one_copy core big later paid hz hx hy h.xz.symm h.zy
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn a (mass_or T.wt_nn b c)).trans_eq
    (by ring))
  rintro i ⟨seen,one|two|three⟩
  · exact .inl ⟨seen,one⟩
  · exact .inr (.inl ⟨by rw [Finset.insert_comm]; exact seen,two⟩)
  exact .inr (.inr ⟨rotate_seen (a:=sec x) (b:=sec y) (c:=sec z) seen,three⟩)

#print axioms one_copy
#print axioms copies
end ConcreteF.Windows.Support

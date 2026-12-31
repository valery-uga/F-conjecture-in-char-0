import CrossedChild

/-!
# Double representatives from a single horizontal marker

The moving vertex needs a transverse point of each other color.
One instance of Spread, at direction 1, is sufficient. In the child
chart the nonhorizontal sides already give two of the required pairs.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.MoveVertex (repeats)
noncomputable section
namespace ConcreteF.Windows.Two
set_option maxHeartbeats 1050000
set_option maxRecDepth 4400

private theorem perm {Q : Fin 4 → Fin 4 → Prop} {a b c : Fin 4}
    (sym : ∀ i j, Q i j → Q j i)
    (seen : ({a,b,c} : Finset (Fin 4)) = {1,2,3})
    (ab : Q a b) (ac : Q a c) (bc : Q b c) :
    Q 2 3 ∧ Q 1 3 ∧ Q 1 2 := by
  have cases : ∀ i j l : Fin 4, ({i,j,l} : Finset (Fin 4)) = {1,2,3} →
      (i=1 ∧ j=2 ∧ l=3) ∨ (i=1 ∧ j=3 ∧ l=2) ∨
      (i=2 ∧ j=1 ∧ l=3) ∨ (i=2 ∧ j=3 ∧ l=1) ∨
      (i=3 ∧ j=1 ∧ l=2) ∨ (i=3 ∧ j=2 ∧ l=1) := by decide +kernel
  have ba := sym _ _ ab
  have ca := sym _ _ ac
  have cb := sym _ _ bc
  rcases cases _ _ _ seen with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by assumption⟩


theorem flat_spread {u : ℕ} {χ : RatFunc Ground → Fin 4}
    (hit : seen {0,1,RatFunc.X} χ) (o : Child.off χ u) : Spread (plane u) χ 1 := by
  have names := SecondChart.seen_three.mp hit
  have dist : χ 0 ≠ χ 1 := (by decide +kernel : ∀ i j l : Fin 4,
    ({i,j,l} : Finset (Fin 4)) = {1,2,3} → i ≠ j) _ _ _ names
  obtain ⟨a,b,c⟩ := Child.X_points u
  have zero : ¬runs (0:RatFunc Ground) 1 RatFunc.X := by
    rintro ⟨t,e⟩
    exact variable_varies ⟨t,by simpa using e⟩
  have one : ¬runs (1:RatFunc Ground) 1 RatFunc.X := by
    rintro ⟨t,e⟩
    exact variable_varies ⟨1+t,by simpa using e⟩
  exact perm (Q:=Pair (plane u) χ 1) (fun _ _ => Pair.flip) names
    ((Child.off_exit o).pair a b dist 1)
    ⟨_,a,_,c,rfl,rfl,zero⟩ ⟨_,b,_,c,rfl,rfl,one⟩

variable {k : Type*} [Field k] {B : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}

theorem spread_singleton (w : Spread B χ 1) {C : Finset (RatFunc k)} (inc : B ⊆ C)
    (d : ¬ Doubles C χ) :
    ∃ (p : Paint) (a b c : ↥B), p.val (χ a) = 1 ∧ p.val (χ b) = 2 ∧
      p.val (χ c) = 3 ∧ ¬runs a.val 1 b ∧ ¬runs a.val 1 c ∧
      ∀ t ∈ C, χ t = p.val.symm 1 → t = a.val := by
  obtain ⟨i,hi⟩ := not_forall.mp d
  have e := w
  obtain ⟨a,ha,ca⟩ := hit e i
  have unique (t) (mt : t ∈ C) (ct : χ t = i.succ) : t = a :=
    Classical.byContradiction (fun ne => hi ⟨t,mt,a,inc ha,ne,ct,ca⟩)
  obtain ⟨p,y,z,cp,py,pz,oy,oz⟩ := e.off (Fin.succ_ne_zero i) (x := a)
    (fun t mt ct => by rw [unique t (inc mt) ct]; exact base_runs _ _)
  exact ⟨p,⟨a,ha⟩,y,z,(congrArg p.val ca).trans cp,py,pz,oy,oz,
    fun t mt ct => unique t mt (ct.trans (p.val.symm_apply_eq.mpr cp.symm))⟩

variable {T : Table Ground} {m : Posn Ground} {u r t v : ℕ}

theorem spread_select {χ : RatFunc Ground → Fin 4} (uv : u ≤ v) (w : Spread (plane u) (χ ∘ m) 1)
    (d : ¬ Doubles (plane v) (χ ∘ m)) :
    ∃ (p : Paint) (x y z : ↥(points u)), trial m v p x y z χ := by
  obtain ⟨p,a,b,c,ca,cb,cc,offb,offc,unique⟩ := spread_singleton w (plane_mono uv) d
  obtain ⟨x,hx,xa⟩ := Finset.mem_image.mp a.property
  obtain ⟨y,hy,yb⟩ := Finset.mem_image.mp b.property
  obtain ⟨z,hz,zc⟩ := Finset.mem_image.mp c.property
  rw [←xa,←yb] at offb
  rw [←xa,←zc] at offc
  refine ⟨p,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,mt horizontal_of_slope offb,mt horizontal_of_slope offc,
    ⟨?_,?_,?_⟩,?_⟩
  · change χ (m (sec x)) = _
    rw [xa]; exact p.val.eq_symm_apply.mpr ca
  · change χ (m (sec y)) = _
    rw [yb]; exact p.val.eq_symm_apply.mpr cb
  · change χ (m (sec z)) = _
    rw [zc]; exact p.val.eq_symm_apply.mpr cc
  intro t mt ne ct
  exact ne (sec_injective ((unique _ (Finset.mem_image_of_mem _ mt) ct).trans xa.symm))

theorem spread_doubles (core : Core T) (a : Third.Rates u r t) (hm : small omegaK u m)
    (room : 4*r+repeats r+22 ≤ v) (paid : v ≤ actionDepth) (rays : RayInput T m u r v) :
    mass T.wt (fun i => Spread (plane u) (T.colors i ∘ m) 1 ∧
      ¬ Doubles (plane v) (T.colors i ∘ m)) ≤ (u:ℝ)⁻¹ := by
  have uv := a.ur.trans (show r ≤ v by omega)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le T.wt T.wt_nn (one T m u v)).trans ?_)
  · rintro i ⟨w,miss⟩
    obtain ⟨p,x,y,z,q⟩ := spread_select uv w miss
    exact ⟨(p,x,y,z),q⟩
  refine (Finset.sum_le_sum (fun q _ => per_triangle core a hm room paid rays q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact charge a


theorem from_marker (core : Core T) (large : primeP ≤ u) (hm : small omegaK u m)
    (paid : jump 28 u ≤ actionDepth) :
    mass T.wt (fun i => seen {0,1,RatFunc.X} (T.colors i ∘ m) ∧
      Child.off (T.colors i ∘ m) u ∧ ¬Doubles (plane (jump 28 u)) (T.colors i ∘ m)) ≤ (u:ℝ)⁻¹ := by
  have a := Third.standard large
  have h := first_level u
  have c := (RayInitial.unit_chart (a.u100.trans a.ur)).trans (second_level (a.u100.trans a.ur) h)
  have v := (jump_order (by decide : 27 ≤ 28) u).trans paid
  have two := spread_doubles core a hm (c.trans (jump_order (by decide) _)) paid
    (ray_input core a.u100 hm a.ur h v)
  exact (mass_mono T.wt_nn (fun _ h => ⟨flat_spread h.1 h.2.1,h.2.2⟩)).trans two

#print axioms from_marker
end ConcreteF.Windows.Two

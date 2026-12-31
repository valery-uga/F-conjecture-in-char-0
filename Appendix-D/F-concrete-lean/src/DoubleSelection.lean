import ThirdComplete
import MoveVertexCover

/-!
# Finding the nonhorizontal triangle needed for a second representative

Use the direction 1 in the positive side certificate. If a color is
represented only once, both other colors must occur off the horizontal
line through its unique point. The resulting triple already has the
two unequal slope tests required by the moving-vertex construction.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Windows.Two
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {k : Type*} [Field k] {B : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}
    {x y z : k × k} {h : RatFunc k}

theorem sec_injective : Function.Injective (sec (k := k)) := by
  intro p q e
  have a : p.1 = q.1 := Classical.byContradiction (fun ne => (sec_ne ne) e)
  unfold sec lin at e
  rw [a] at e
  exact Prod.ext a (RatFunc.C_injective (add_left_cancel e))

theorem horizontal_of_slope (e : x.1 = y.1) : runs (sec x) 1 (sec y) := by
  refine ⟨y.2-x.2,?_⟩
  simp only [sec,lin,map_sub,e,mul_one]
  ring

theorem hit (w : Spread B χ h) (i : Fin 3) : ∃ r ∈ B, χ r = i.succ := by
  obtain ⟨r,hr,s,hs,cr,cs,_⟩ := w.2.2
  obtain ⟨_,_,t,ht,_,ct,_⟩ := w.2.1
  fin_cases i
  · exact ⟨_,hr,cr⟩
  · exact ⟨_,hs,cs⟩
  exact ⟨_,ht,ct⟩

theorem named (p : Paint) :
    MoveVertex.named (p.val.symm 1) (p.val.symm 2) (p.val.symm 3) := by
  exact (by decide +kernel : ∀ q : Paint, ({q.val.symm 1,q.val.symm 2,q.val.symm 3} :
    Finset (Fin 4)) = {1,2,3}) p

theorem singleton (w : Weak B χ) {C : Finset (RatFunc k)} (inc : B ⊆ C)
    (d : ¬ Doubles C χ) :
    ∃ (p : Paint) (a b c : ↥B), p.val (χ a) = 1 ∧ p.val (χ b) = 2 ∧
      p.val (χ c) = 3 ∧ ¬runs a.val 1 b ∧ ¬runs a.val 1 c ∧
      ∀ t ∈ C, χ t = p.val.symm 1 → t = a.val := by
  obtain ⟨i,hi⟩ := not_forall.mp d
  have e := w.spread 1
  obtain ⟨a,ha,ca⟩ := hit e i
  have unique (t) (mt : t ∈ C) (ct : χ t = i.succ) : t = a :=
    Classical.byContradiction (fun ne => hi ⟨t,mt,a,inc ha,ne,ct,ca⟩)
  obtain ⟨p,y,z,cp,py,pz,oy,oz⟩ := e.off (Fin.succ_ne_zero i) (x := a)
    (fun t mt ct => by rw [unique t (inc mt) ct]; exact base_runs _ _)
  exact ⟨p,⟨a,ha⟩,y,z,(congrArg p.val ca).trans cp,py,pz,oy,oz,
    fun t mt ct => unique t mt (ct.trans (p.val.symm_apply_eq.mpr cp.symm))⟩

variable {u v : ℕ} {m : Posn Ground}

def trial (m : Posn Ground) (v : ℕ) (p : Paint) (x y z : Ground × Ground)
    (χ : RatFunc Ground → Fin 4) : Prop :=
  x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧
    MoveVertex.fail x y z m (p.val.symm 1) (p.val.symm 2) (p.val.symm 3) (points v) χ

theorem select {χ : RatFunc Ground → Fin 4} (uv : u ≤ v) (w : Weak (plane u) (χ ∘ m))
    (d : ¬ Doubles (plane v) (χ ∘ m)) :
    ∃ (p : Paint) (x y z : ↥(points u)), trial m v p x y z χ := by
  obtain ⟨p,a,b,c,ca,cb,cc,offb,offc,unique⟩ := singleton w (plane_mono uv) d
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

#print axioms singleton
#print axioms select
end ConcreteF.Windows.Two

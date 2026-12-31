import RayMatrixStages
import RayMatrixParams

/-!
# A complete prefix of the affine sampler

The laws T and H are chosen first. All endpoints are known and small at
that point. No condition on the later direction or interpolation law
enters these choices.
-/
open scoped Classical
open ExplicitCurve (E)
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {w : k} {T : ℕ → Law k} {H Z R : Law k}
    {δ : ℝ} {b d M L : ℕ}

theorem pairSet_small
    (xs : ∀ j < L, ∀ x ∈ (T (j+1)).support, RatFunc.C x ∈ opSet w d)
    (hs : ∀ h ∈ H.support, RatFunc.C h ∈ opSet w d)
    {e : k × k} (he : e ∈ pairSet T H L) :
    RatFunc.C e.1 ∈ opSet w (d+1) ∧ RatFunc.C e.2 ∈ opSet w (d+1) := by
  obtain ⟨⟨j,hj,a⟩,c,_⟩ := mem_pairSet.mp he
  have x := xs j hj _ a
  refine ⟨opSet_mono _ (Nat.le_succ _) x,?_⟩
  have z := opSet_add (hs _ c) x
  rwa [← map_add,sub_add_cancel] at z

theorem pairSet_nonempty (T : ℕ → Law k) (l : 0 < L) (a : AffineAt w d H)
    (hd : 100 ≤ d) : (pairSet T H L).Nonempty := by
  have ne : (T (0+1)).support.Nonempty := by
    by_contra! bad
    have v := (T (0+1)).law.total
    have em : IsEmpty ↥(T (0+1)).support := ⟨fun x => by simpa [bad] using x.property⟩
    simp at v
  obtain ⟨x,hx⟩ := ne
  by_contra! bad
  have all (h) (hh : h ∈ H.support) : h = -x := by
    apply eq_neg_of_add_eq_zero_left
    by_contra nz
    have member : (x,h+x) ∈ pairSet T H L :=
      mem_pairSet.mpr ⟨⟨0,l,hx⟩,by simpa using hh,nz⟩
    simp [bad] at member
  have t := a.point (le_refl _) (-x)
  have eq : H.avg (fun h => flag (h = -x)) = 1 :=
    (H.congr (g := fun _ => 1) (fun h hh => flag_true (all h hh))).trans (H.avg_const 1)
  rw [eq] at t
  have u : (100:ℝ) ≤ d := by exact_mod_cast hd
  have p : (d:ℝ)⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) u
  linarith only [t,p]

variable [CharZero k]

theorem prefix_of_affine (hb : 100 ≤ b) (hm : M ≤ b) (hl : L ≤ b)
    (rate : (b:ℝ)⁻¹ ≤ δ^2)
    (hr : ∀ r ∈ R.support, RatFunc.C r ∈ opSet w b)
    (t : ∀ j, AffineAt w (grade b j) (T j)) (h : AffineAt w (grade b (L+1)) H) :
    Prefix w (beforeZ b) T H R δ M L := by
  let d := E (E (grade b (L+1)))
  have room : d+3 ≤ beforeZ b := (grade_next hb (L+1)).trans (grade_budget hb hl)
  have xh (j) (hj : j < L) : E (E (grade b (j+1))) ≤ grade b (L+1) :=
    (Nat.le_add_right _ 3).trans ((grade_next hb (j+1)).trans (grade_mono b (by omega)))
  have hg : grade b (L+1) ≤ d := (E.grows _).trans (E.grows _)
  have xs (j) (hj : j < L) (x) (hx : x ∈ (T (j+1)).support) :
      RatFunc.C x ∈ opSet w d := opSet_mono w ((xh j hj).trans hg) ((t _).small x hx)
  have hs (y) (hy : y ∈ H.support) : RatFunc.C y ∈ opSet w d := h.small y hy
  refine ⟨fun e he => ?_,fun j hj i hi => opSet_mono w (by omega) (xs j hj i hi),
    fun y hy => opSet_mono w (by omega) (hs y hy),?_⟩
  · obtain ⟨x,y⟩ := pairSet_small xs hs he
    exact ⟨opSet_mono _ (by omega) x,opSet_mono _ (by omega) y⟩
  intro n Z inc z
  have hn := (beforeZ_ge b).trans inc
  have hn' : d ≤ n := (Nat.le_add_right _ 3).trans (room.trans inc)
  have hrate := inv_rate hb (grade_ge b (L+1)) rate
  refine ⟨?_,?_,?_,?_,fun y => h.point hrate y⟩
  · intro j hj
    have db : b ≤ E (E (grade b j)) :=
      (grade_ge b j).trans ((E.grows _).trans (E.grows _))
    exact stage_of_affine (t j).small (hb.trans db) (hm.trans db)
      (inv_rate hb db rate) (t (j+1)) h z (grade_next hb j) (xh j hj) (hg.trans hn')
  · intro j _ r rr
    exact (t (j+1)).scale (inv_rate hb (grade_ge b _) rate) (R.nz _ rr)
      (opSet_mono _ (grade_ge b _) (hr _ rr))
  · intro r rr
    exact h.scale hrate (R.nz _ rr) (opSet_mono _ (grade_ge b _) (hr _ rr))
  · intro r rr
    exact z.scale (inv_rate hb hn rate) (H.nz _ rr) (opSet_mono _ hn' (hs r rr))

theorem make_prefix (w : k) (hb : 100 ≤ b) (hm : M ≤ b) (hl : L ≤ b)
    (rate : (b:ℝ)⁻¹ ≤ δ^2) (hr : ∀ r ∈ R.support, RatFunc.C r ∈ opSet w b) :
    ∃ (T : ℕ → Law k) (H : Law k), Prefix w (beforeZ b) T H R δ M L := by
  choose T t using fun j => affine_at w (hb.trans (grade_ge b j))
  obtain ⟨H,h⟩ := affine_at w (hb.trans (grade_ge b (L+1)))
  exact ⟨T,H,prefix_of_affine hb hm hl rate hr t h⟩

#print axioms pairSet_nonempty
#print axioms make_prefix
end ConcreteF.RayMatrix

import RayMatrixNet

/-! # A common pair of nearby translates and the squared bound in (5) -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {T X H Z : Law k} {K : k → k → ℝ}
  {a : k → ℝ} {s : k} {δ : ℝ} {D M : ℕ}

theorem equal_records (size : recordCount D ≤ M)
    (r : Fin (M+1) → Cells D D → Cells D D) :
    ∃ u v : Fin (M+1), u ≠ v ∧ r u = r v := by
  by_contra! fail
  have one : Function.Injective r := fun i j e => by
    by_contra ne
    exact fail i j ne e
  have h := Fintype.card_le_of_injective r one
  simp only [Cells,Fintype.card_fun,Fintype.card_fin] at h
  unfold recordCount cellCount at size
  omega

theorem close_translates (count : Counts δ D M) (hk : Kernel K)
    (tr : ∀ x ∈ X.support, Trans Z (δ^2) x)
    (tn : ∀ u : ℕ, u ≤ M → Trans X (δ^2) u) (H : Law k) :
    ∃ u ≤ M, ∃ v ≤ M, u ≠ v ∧ ∀ b : k → ℝ, UnitBound b →
      dSq X H Z K (tau (u:k) b - tau (v:k) b) ≤ 177*δ^2 := by
  obtain ⟨code,near⟩ := net H count hk tr
  have reps (c : Cells D D) : ∃ a : k → ℝ, UnitBound a ∧
      ((∃ b : k → ℝ, UnitBound b ∧ code b = c) → code a = c) := by
    by_cases ok : ∃ b : k → ℝ, UnitBound b ∧ code b = c
    · obtain ⟨b,hb,h⟩ := ok
      exact ⟨b,hb,fun _ => h⟩
    exact ⟨0,fun _ => by simp,fun h => False.elim (ok h)⟩
  choose rep good eq using reps
  let r := fun u : Fin (M+1) => fun c => code (tau (u.val:k) (rep c))
  obtain ⟨u,v,ne,rec⟩ := equal_records count.many r
  refine ⟨u.val,Nat.le_of_lt_succ u.isLt,v.val,Nat.le_of_lt_succ v.isLt,
    fun e => ne (Fin.ext e),?_⟩
  intro b hb
  let a := rep (code b)
  have ha : UnitBound a := good _
  have he : code a = code b := eq _ ⟨b,hb,rfl⟩
  have p := dSq_trans H Z hk (bounded_sub hb ha) (tn _ (Nat.le_of_lt_succ u.isLt))
  have q := dSq_trans H Z hk (bounded_sub ha hb) (tn _ (Nat.le_of_lt_succ v.isLt))
  rw [tau_sub] at p q
  have me : code (tau (u.val:k) a) = code (tau (v.val:k) a) := congrFun rec (code b)
  have mid := near (tau (u.val:k) a) (tau (v.val:k) a) (fun _ => ha _) (fun _ => ha _) me
  have z := dSq_chain X H Z K (tau u.val b) (tau u.val a) (tau v.val a) (tau v.val b)
  linarith only [z,mid,near _ _ ha hb he,near _ _ hb ha he.symm,
    (abs_le.mp p).2,(abs_le.mp q).2]

theorem Stage.swap (stage : Stage T X H Z δ M) : Stage T X Z H δ M := by
  refine ⟨stage.zx,stage.hx,stage.xt,stage.xn,?_⟩
  intro s hs u hu v hv ne
  obtain ⟨x,h,z,t⟩ := stage.scaled s hs u hu v hv ne
  exact ⟨x,z,h,t⟩

variable [CharZero k]

theorem move_bound (count : Counts δ D M) (stage : Stage T X H Z δ M)
    (hk : Kernel K) (hom : Homogeneous K) (ha : UnitBound a) (hs : s ∈ T.support) :
    dSq X H Z K (tau s a - a) ≤ 197*δ^2 := by
  obtain ⟨u,hu,v,hv,ne,close⟩ := close_translates count hk stage.zx stage.xn H
  let r := ratio s u v
  have nz : (u:k)-(v:k) ≠ 0 := sub_ne_zero.mpr (fun eq => ne (Nat.cast_injective eq))
  have hr : r ≠ 0 := div_ne_zero (T.nz _ hs) nz
  have er : r*((u:k)-v) = s := div_mul_cancel₀ _ nz
  obtain ⟨tx,th,tz,tt⟩ := stage.scaled s hs u hu v hv ne
  have hb : Bounded (tau s a - a) 2 := bounded_sub (fun _ => ha _) ha
  have p := dSq_trans H Z hk hb tt
  have q := dSq_scale (a := tau (r*v) (tau s a - a)) hk hom (fun _ => hb _) hr tx th tz
  have e : sigma r (tau (r*v) (tau s a - a)) =
      tau (u:k) (sigma r a) - tau (v:k) (sigma r a) := by
    ext w
    simp only [tau,sigma,Pi.sub_apply]
    rw [show r*w+r*v+s = r*(w+u) by linear_combination -er,mul_add r w (v:k)]
  rw [e] at q
  have c := close (sigma r a) (fun _ => ha _)
  change |dSq X H Z K (tau (r*v) (tau s a - a)) - _| ≤ _ at p
  linarith only [c,(abs_le.mp p).1,(abs_le.mp q).1]

theorem matrix_bound (count : Counts δ D M) (stage : Stage T X H Z δ M)
    (hk : Kernel K) (hom : Homogeneous K) (ha : UnitBound a) (hs : s ∈ T.support) :
    Real.sqrt (dSq X H Z K (tau s a - a) + dSq X Z H (Function.swap K) (tau s a - a))
      ≤ 40*δ := by
  have t := move_bound count stage hk hom ha hs
  have u := move_bound (K := Function.swap K) count stage.swap (fun _ _ => hk _ _)
    (fun r hr _ _ => hom r hr _ _) ha hs
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) count.pos.le,by
    linarith only [t,u,sq_nonneg δ]⟩

#print axioms move_bound
#print axioms matrix_bound
end ConcreteF.RayMatrix

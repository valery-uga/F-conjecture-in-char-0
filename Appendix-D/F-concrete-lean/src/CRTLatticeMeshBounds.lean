import CRTLatticeMesh

/-! # Size and coordinate bounds for every selected multiplier and its inverse -/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1100000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

theorem discGrid_bounds {δ : ℝ} {m : ℕ} (hδ : 0 < δ) (z : ↥(discGrid δ m)) :
    ‖z.val‖ ≤ max 1 (2*(m:ℝ)*δ) ∧ ‖z.val⁻¹‖ ≤ max 1 δ⁻¹ := by
  obtain ⟨z,hz⟩ := z
  rcases Finset.mem_insert.mp hz with eq|h
  · simp [eq]
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
  obtain ⟨ij,hij,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨i,j⟩ := ij
  obtain ⟨ik,jk⟩ := Finset.mem_product.mp hij
  have up {a : ℤ} (ha : a ∈ Finset.Icc (-(m:ℤ)) (m:ℤ)) : |(a:ℝ)| ≤ m := by
    apply abs_le.mpr
    exact_mod_cast Finset.mem_Icc.mp ha
  have down {a : ℤ} (ha : a ≠ 0) : (1:ℝ) ≤ |(a:ℝ)| := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast (show 1 ≤ a.natAbs from Int.natAbs_pos.mpr ha)
  have re : |(discPoint δ (i,j)).re| = |(i:ℝ)| * δ := by
    simp [discPoint,abs_mul,abs_of_pos hδ]
  have im : |(discPoint δ (i,j)).im| = |(j:ℝ)| * δ := by
    simp [discPoint,abs_mul,abs_of_pos hδ]
  have large : δ ≤ ‖discPoint δ (i,j)‖ := by
    by_cases h : i = 0
    · have nj : j ≠ 0 := fun e => ne (by simp [discPoint,h,e])
      apply le_trans _ (Complex.abs_im_le_norm _)
      rw [im]
      exact le_mul_of_one_le_left hδ.le (down nj)
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [re]
    exact le_mul_of_one_le_left hδ.le (down h)
  refine ⟨le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_max_of_le_right ?_),?_⟩
  · rw [re,im,← add_mul,two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (up ik) (up jk)) hδ.le
  · rw [norm_inv]
    exact le_max_of_le_right (inv_anti₀ hδ large)

variable {P : Finset Place} (M : Mesh P)

def archGrid (i : InfinitePlace Ground) := discMesh M.a (M.e i) (M.b i)

theorem archGrid_pos (v) : 0 < archGrid M v := discMesh_pos M.ha (M.he _) (M.hb _)

theorem mesh_arch_bound (T : M.Net) (s : M.Index T) (v : InfinitePlace Ground) :
    ‖(meshIdele M T s).val.1 v‖ ≤ max 1 (2*(gridSize M v : ℝ)*archGrid M v) ∧
    ‖((meshIdele M T s)⁻¹).val.1 v‖ ≤ max 1 (archGrid M v)⁻¹ :=
  discGrid_bounds (archGrid_pos M v) (s.1 v)

variable {t : ℕ}

theorem gridSize_bound (ub : ∀ v, M.U v ≤ t) (small : ∀ v, (archGrid M v)⁻¹ ≤ t)
    (v : InfinitePlace Ground) :
    gridSize M v ≤ 1 + t*t := by
  refine Nat.add_le_add_left ?_ 1
  rw [Nat.ceil_le,Nat.cast_mul,div_eq_mul_inv]
  exact mul_le_mul (ub v) (small v) (inv_pos.mpr (archGrid_pos M v)).le (Nat.cast_nonneg _)

theorem mesh_norm (ht : primeP ≤ t) (T : M.Net) (s : M.Index T)
    (ub : ∀ v, M.U v ≤ t) (grid : ∀ v, archGrid M v ≤ t)
    (small : ∀ v, (archGrid M v)⁻¹ ≤ t)
    (vBound : ∀ v, M.V v ≤ t) (eBound : ∀ v, (M.E v*M.threshold v)⁻¹ ≤ t) :
    Capped (meshIdele M T s).val (E t) ∧ Capped ((meshIdele M T s)⁻¹).val t := by
  have b : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have one : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have next : (t:ℝ) ≤ E t := Nat.cast_le.mpr (E.grows _)
  have bound : 2*(1+t*t)*t ≤ E t := by
    have lo : 2 ≤ t := by omega
    have m := Within.start lo (Nat.le_refl t)
    have z := Within.start lo (show 1 ≤ t by omega)
    have a := ((Within.start lo lo).mul (z.add (m.mul m))).mul m
    exact a.pay (Nat.le_trans (by decide) b)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro v
    refine (mesh_arch_bound M T s v).1.trans (max_le (one.trans next) ?_)
    have n : (gridSize M v : ℝ) ≤ 1 + (t:ℝ)*t := by
      exact_mod_cast gridSize_bound M ub small v
    have g := archGrid_pos M v
    refine le_trans ?_ (show 2*(1+(t:ℝ)*t)*t ≤ (E t:ℝ) by exact_mod_cast bound)
    gcongr
    exact grid v
  · exact fun v => (mesh_finite_bound M T s v).1.trans ((max_le one (vBound v)).trans next)
  · exact fun v => (mesh_arch_bound M T s v).2.trans (max_le one (small v))
  · intro v
    have p := M.threshold_pos v
    have low : M.E v * M.threshold v ≤ M.threshold v :=
      mul_le_of_le_one_left p.le (M.hE' v).le
    have h := inv_anti₀ (mul_pos (M.hE v) p) low
    exact (mesh_finite_bound M T s v).2.trans (max_le one (h.trans (eBound v)))

theorem mesh_size_budget (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (vBound : ∀ v, M.V v ≤ t) (eBound : ∀ v, (M.E v*M.threshold v)⁻¹ ≤ t)
    (ub : ∀ v, M.U v ≤ t) (small : ∀ v, (archGrid M v)⁻¹ ≤ t) :
    Fintype.card (M.Index (meshNet M ht cap vBound eBound)) ≤ E (E (netDepth t)) := by
  apply (meshIndex_card M ht cap vBound eBound).trans
  let Z := E (netDepth t)
  let C := (opSet omegaK (netDepth t)).card
  have tm : t ≤ netDepth t :=
    (((E.grows t).trans (E.grows _)).trans (E.grows _)).trans (Nat.le_succ _)
  have tz : t ≤ Z := tm.trans (E.grows _)
  have b : 100 ≤ Z := (show 100 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (ht.trans tz))
  have lo : 2 ≤ Z := by omega
  have c : C ≤ Z := opSet_card_step_E _ (ht.trans tm)
  have pcount : P.card ≤ Z := by
    have k := support_count_le_E ht (Nat.le_refl t) (ExplicitCurve.P.grows _)
    have sub : P ⊆ primeList Ground t := fun v hv => mem_primeList.mpr (cap v hv)
    exact ((Finset.card_le_card sub).trans k).trans (E.mono tm)
  have acount : Fintype.card (InfinitePlace Ground) ≤ Z := by
    have cg := count_complex
    have dim : dimD ≤ E t := (dimWithin ht).pay (primeP_prime.one_lt.le.trans ht)
    exact (show Fintype.card (InfinitePlace Ground) ≤ dimD by omega).trans (dim.trans (E.mono tm))
  let A := (2 * (1+t*t)+1)^2 + 1
  have scale : (∏ i, ((2*gridSize M i+1)^2+1)) ≤ A ^ Fintype.card (InfinitePlace Ground) := by
    rw [← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod' (fun i _ => by unfold A; gcongr; exact gridSize_bound M ub small i)
  refine (Nat.mul_le_mul_right _ scale).trans ?_
  have u := Within.start lo tz
  have two := Within.start lo lo
  have one := Within.start lo (show 1 ≤ Z by omega)
  have wa := ((((two.mul (one.add (u.mul u))).add one).pow two).add one)
  have x := wa.pow (Within.start lo acount)
  have y := ((Within.start lo c).add one).pow (Within.start lo pcount)
  exact (x.mul y).pay (Nat.le_trans (by decide) b)

#print axioms mesh_norm
#print axioms mesh_size_budget
end ConcreteF.CRT.Lattice

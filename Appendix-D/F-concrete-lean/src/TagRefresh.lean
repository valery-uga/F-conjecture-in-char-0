import TagCompare

/-! Refreshing witness accuracy without changing the original place labels. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_arch sites_fin)
open ConcreteF.TriEnergy.Signed (moveConst atCore)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 470000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x t : ℕ} (o : Offer T x)

def priceSeed (x : ℕ) := jump 3 x

theorem funded (hx : Outer x) :
    priceSeed x ≤ depth 999993 ∧ Price.limit (priceSeed x) ≤ jump 10000 x ∧
    tolerance x ≤ ((Price.need (priceSeed x):ℝ)^8)⁻¹ := by
  have big := hx.large.trans ((jump 3).grows x)
  have paid : priceSeed x ≤ depth 999993 :=
    ((jump 3).mono hx.2).trans (jump_depth (by decide) (by decide))
  have lim : Price.limit (priceSeed x) ≤ jump 10000 x :=
    ((E.grows _).trans (E.grows _)).trans
      ((Price.tests_le _).trans (jump_comp (by decide) (by decide)))
  have sz := (Row.Sc.pow_le_P (Regular.p100 (big.trans (Price.need_ge _)))
    (by decide : 8 ≤ 125)).trans lim
  have p : (0:ℝ) < Price.need (priceSeed x) := Nat.cast_pos.mpr
    (primeP_prime.pos.trans_le (big.trans (Price.need_ge _)))
  refine ⟨paid,lim,inv_anti₀ (pow_pos p _) ?_⟩
  exact_mod_cast sz

theorem as_constant (sync : Synced o) (hx : Outer x)
    (old : o.w 0 ≤ t) (fit : E (E t) ≤ jump 620000 (o.w 0)) :
    placed T 1 t (E (E t)) t (((Price.need (priceSeed x):ℝ)^8)⁻¹)
      (Positive.pad (siteMap ((E.grows _).trans ((o.earlier 0).trans old))) (joint o)) := by
  have eq : Row.motion (1 : RatFunc Ground) = moveConst := by
    funext z
    simp [Row.motion,moveConst]
  have a : placed T 1 o.s (jump 620000 (o.w 0)) (o.w 0) (tolerance x) (joint o) := by
    unfold placed
    rw [eq]
    exact synced_motion o sync
  have wp := primeP_prime.pos.trans_le (o.big.trans ((E.grows _).trans (o.earlier 0)))
  exact raise_bound (placed.lift a _ wp old fit) (inv_nonneg.mpr (Nat.cast_nonneg _))
    (funded hx).2.2

def matched (o : Offer T x) (g : ↥(sites t) → T.Point → ℝ) (i : T.Active) :=
  ∀ v, tag o v i → ∃ j : ↥(sites t), j.val = Sum.inr v.val ∧ jointLevel x ≤ atCore T (g j) i

theorem refresh (core : Core T) (hx : Outer x) (sync : Synced o)
    (old : o.w 0 ≤ t) (fit : E (E t) ≤ jump 620000 (o.w 0)) (large : jump 10000 x ≤ t)
    {g : ↥(sites t) → T.Point → ℝ}
    (fresh : placed T 1 t (E (E t)) t (tolerance x) g)
    (cover : mass T.wt (fun i => childAt T x i ∧ ¬∃ v, jointLevel x ≤ atCore T (g v) i) ≤ allowance) :
    mass T.wt (fun i => ¬matched o g i) ≤ 2*allowance := by
  obtain ⟨paid,lim,price⟩ := funded hx
  obtain ⟨_,top,rate⟩ := joint_level hx
  have up : x+2 ≤ P (priceSeed x) :=
    (Nat.add_le_add ((jump 3).grows _) (by decide : 2 ≤ 9)).trans
      (SecondChart.plus_nine (Regular.p100 (hx.large.trans ((jump 3).grows _))))
  have big := hx.large.trans ((jump 3).grows x)
  have tp := primeP_prime.pos.trans_le (hx.large.trans (((jump 10000).grows _).trans large))
  have c := compare_sites core big paid rate top (lim.trans large) tp le_rfl
    ((plane_depth x).trans (opSet_mono _ up)) (plane_linear x) (opSet_one _ _)
    ⟨0,1,by simp [lin]⟩ one_ne_zero (as_constant o sync hx old fit)
    (raise_bound fresh (inv_nonneg.mpr (Nat.cast_nonneg _)) price)
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cover c).trans_eq (by ring))
  intro i bad
  by_contra skip
  apply bad
  intro v hit
  obtain ⟨j,eq,high⟩ := joint_tag o hit
  have e : ∃ k, jointLevel x ≤ atCore T (g k) i := by
    by_contra miss
    exact skip (.inl ⟨hit.1,miss⟩)
  obtain ⟨k,hk⟩ := e
  refine ⟨k,?_,hk⟩
  let emb := siteMap ((E.grows o.s).trans ((o.earlier 0).trans old))
  by_cases same : emb j = k
  · rw [←same]
    exact eq
  exact False.elim (skip (.inr ⟨hit.1.2,emb j,k,same,by rw [pad_in]; exact high,hk⟩))

#print axioms refresh
end ConcreteF.Windows.Initial

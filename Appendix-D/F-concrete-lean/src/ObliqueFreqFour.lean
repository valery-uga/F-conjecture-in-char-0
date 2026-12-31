import ObliqueFreqPair
import ObliqueQuartetPair

/-!
# Two partners at the same pole on a common scalar sample

The four affine tests use the same law. Their eight endpoint exceptions
cost at most eight times the input loss. Every forbidden scalar is caught
by one of these tests, since it takes the value zero or one.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.Motions ConcreteF.Windows
open ConcreteF.ManyPole.Ray (low)
open ConcreteF.ObliqueQuartet (first second partner forbidden)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ObliqueFreq
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {n d D : ℕ}
    {r s : Ground} {L : RayLaw.Law Ground} {τ β θ : ℝ}

def returns (χ : RatFunc Ground → Fin 4) (r s : Ground) :=
  χ (C r) = 1 ∧ χ (C (1-s)*X+C s) = 1 ∧ χ (C (1-s)*X+C (s*r)) = 1

def partners (χ : RatFunc Ground → Fin 4) (r s l : Ground) :=
  l ∉ forbidden r s ∧ χ (partner 1 l⁻¹) = 1 ∧ χ (partner r l⁻¹) = 1

theorem Sample.few (sm : Sample L d) (r s : Ground) :
    L.avg (fun l => flag (l ∈ forbidden r s)) ≤ 7*(P d:ℝ)⁻¹ := by
  let B := forbidden r s
  let F (x : ↥B) (i : ↥L.support) := i.val = x.val
  have one (x : ↥B) : mass L.p (F x) ≤ (P d:ℝ)⁻¹ :=
    L.atom (by positivity) sm.atom x.val
  refine le_trans (mass_mono L.law.nn ?_) ((mass_exists_le L.p L.law.nn F).trans
    ((Finset.sum_le_sum (fun x _ => one x)).trans ?_))
  · exact fun i hi => ⟨⟨i.val,hi⟩,rfl⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ObliqueQuartet.forbidden_card r s)
    (by positivity)

theorem Sample.listed (sm : Sample L d) (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (dr : low omegaK d r) (ds : low omegaK d s) {l : Ground} (hl : l ∈ L.support) :
    ObliqueQuartet.Listed (opSet omegaK D) 1 r s l ∧
    ObliqueQuartet.Listed (opSet omegaK D) r 1 s l := by
  have dep : E (E (P d)) ≤ jump 2 d := Price.budget (Price.budget (P_le_jump 0 _))
  have cap := (RayStage.prep big (by decide : 2 < 10)).trans room
  have up := (jump 2).grows d
  have ne : D-4+4 = D := by omega
  have h := ObliqueQuartet.listed_pair (dr.up (by omega : d ≤ D-4)) (ds.up (by omega))
    (l := l) (opSet_mono _ (by omega) (sm.dep l hl))
  rwa [ne] at h

theorem cover_four {Q U V W Y : Ground → Prop}
    (h : ∀ l ∈ L.support, Q l ∨ U l ∨ V l ∨ W l ∨ Y l) :
    1 ≤ L.avg (fun l => flag (Q l)) + L.avg (fun l => flag (U l)) +
      L.avg (fun l => flag (V l)) + L.avg (fun l => flag (W l)) +
      L.avg (fun l => flag (Y l)) := by
  rw [←L.avg_add,←L.avg_add,←L.avg_add,←L.avg_add,←L.avg_const 1]
  apply L.avg_mono
  intro l hl
  have total := (flag_true (h l hl)).symm.le.trans (flag_or_le _ _)
  linarith only [total,flag_or_le (U l) (V l ∨ W l ∨ Y l),flag_or_le (V l) (W l ∨ Y l),
    flag_or_le (W l) (Y l)]

theorem avoid {a b l : Ground} (ha : a ≠ 0) (ab : a ≠ b) (hs : s ≠ 1)
    (f : first a b l ≠ 0) (g : second a s l ≠ 0) (e : second a s l ≠ 1) :
    l ∉ ObliqueQuartet.exceptions a b s := by
  simp only [ObliqueQuartet.exceptions,Finset.mem_insert,Finset.mem_singleton,not_or]
  refine ⟨fun q => g ?_,fun q => f ?_,fun q => e ?_⟩
  · rw [second,q,mul_div_cancel₀ _ ha,sub_self,mul_zero]
  · unfold ObliqueQuartet.first
    linear_combination -(eq_div_iff (sub_ne_zero.mpr ab)).mp q
  unfold second
  linear_combination (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hs) ha)).mp q

theorem clear {χ : RatFunc Ground → Fin 4} {l : Ground}
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1)
    (zero : χ 0 = 3) (var : χ X = 2)
    (a : χ (C (first 1 r l)*X) = 0) (b : χ (C (second 1 s l)*X) = 0)
    (c : χ (C (first r 1 l)*X) = 0) (e : χ (C (second r s l)*X) = 0) :
    l ∉ forbidden r s := by
  have nz {x : Ground} (hx : χ (C x*X) = 0) : x ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul,zero] at hx
    contradiction
  have no {x : Ground} (hx : χ (C x*X) = 0) : x ≠ 1 := by
    rintro rfl
    rw [map_one,one_mul,var] at hx
    contradiction
  simp only [forbidden,Finset.mem_insert,Finset.mem_union,not_or]
  exact ⟨fun q => no a (by simp [ObliqueQuartet.first,q]),
    avoid one_ne_zero hr1.symm hs (nz a) (nz b) (no b),
    avoid hr hr1 hs (nz c) (nz e) (no e)⟩

def freq (L : RayLaw.Law Ground) (χ : RatFunc Ground → Fin 4) (W : Ground → Ground) :=
  L.avg (fun l => flag (χ (C (W l)*X) ≠ 0))

theorem enough_sharp (sm : Sample L d) (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (dr : low omegaK d r) (ds : low omegaK d s) (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1)
    {χ : RatFunc Ground → Fin 4} (rule : QuartetsOn (opSet omegaK D) χ)
    (zero : χ 0 = 3) (var : χ X = 2) (one : χ 1 = 1) (ret : returns χ r s)
    (price : θ+16*τ ≤ 1)
    (f₁ : freq L χ (first 1 r) ≤ 4*τ) (f₂ : freq L χ (second 1 s) ≤ 4*τ)
    (f₃ : freq L χ (first r 1) ≤ 4*τ) (f₄ : freq L χ (second r s) ≤ 4*τ) :
    θ ≤ L.avg (fun l => flag (partners χ r s l)) := by
  have total : 1 ≤ L.avg (fun l => flag (partners χ r s l)) +
      freq L χ (first 1 r) + freq L χ (second 1 s) +
      freq L χ (first r 1) + freq L χ (second r s) := by
    apply cover_four
    intro l hl
    by_cases a : χ (C (first 1 r l)*X) = 0
    · by_cases b : χ (C (second 1 s l)*X) = 0
      · by_cases c : χ (C (first r 1 l)*X) = 0
        · by_cases e : χ (C (second r s l)*X) = 0
          · have out := clear hr hr1 hs zero var a b c e
            exact .inl ⟨out,ObliqueQuartet.force_pair rule (sm.listed big room dr ds hl)
                hr hr1 hs out zero var one ret.1 ret.2.1 ret.2.2 a b c e⟩
          exact .inr (.inr (.inr (.inr e)))
        exact .inr (.inr (.inr (.inl c)))
      exact .inr (.inr (.inl b))
    exact .inr (.inl a)
  linarith only [price,total,f₁,f₂,f₃,f₄]

theorem cost_three_quarters (big : 100 ≤ d) (small : τ ≤ 1/128) :
    3/4 + 16*τ + 7*(P d:ℝ)⁻¹ ≤ 1 := by
  have lo : (100:ℝ) ≤ P d := by exact_mod_cast big.trans (P.grows d)
  linarith only [small,inv_anti₀ (by norm_num : (0:ℝ) < 100) lo]

theorem cost_two_thirds (big : 100 ≤ d) (small : τ ≤ 1/64) :
    2/3 + 16*τ + 7*(P d:ℝ)⁻¹ ≤ 1 := by
  have lo : (100:ℝ) ≤ P d := by exact_mod_cast big.trans (P.grows d)
  linarith only [small,inv_anti₀ (by norm_num : (0:ℝ) < 100) lo]

theorem four_sharp (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (hm : small omegaK d m) (test : T.tests omegaK D)
    (size : (T.expand omegaK D).card ≤ 2*T.core.card) (p : Paint)
    (sm : Sample L d) (A : T.Active → Prop)
    (ex₀ : Excludes T A (m 0) d τ β) (exX : Excludes T A (m X) d τ β)
    (inc : n+2 ≤ d) (dr : C r ∈ opSet omegaK n) (ds : C s ∈ opSet omegaK n)
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1)
    (price : θ+16*τ ≤ 1) :
    mass T.wt (fun i => A i ∧ named T m (jump 10 d) p i ∧
      returns (p.val ∘ T.colors i ∘ m) r s ∧
      L.avg (fun l => flag (partners (p.val ∘ T.colors i ∘ m) r s l)) < θ) ≤ 8*β := by
  let χ (i : T.Active) := p.val ∘ T.colors i ∘ m
  let B (W : Ground → Ground) (i : T.Active) :=
    A i ∧ named T m (jump 10 d) p i ∧ 4*τ ≤ freq L (χ i) W
  have affine {W : Ground → Ground} {a b : Ground} (nz : a ≠ 0)
      (da : low omegaK d a) (db : low omegaK d b)
      (eq : ∀ l, W l = a*l+b) : mass T.wt (B W) ≤ 2*β := by
    rw [show W = fun l => a*l+b from funext eq]
    exact pair_mass big room hm test size p sm A ex₀ exX nz da db
  have first_bound {a b : Ground} (da : low omegaK n a)
      (db : low omegaK n b) (ne : b ≠ a) : mass T.wt (B (first a b)) ≤ 2*β :=
    affine (sub_ne_zero.mpr ne) ((db.sub da).up (by omega)) (low.one _ _)
      (fun _ => add_comm _ _)
  have second_bound {a : Ground} (da : low omegaK n a) (ne : a ≠ 0) :
      mass T.wt (B (second a s)) ≤ 2*β := by
    have cost : low omegaK n s := ds
    exact affine (mul_ne_zero (sub_ne_zero.mpr hs) ne)
      (((cost.sub (low.one _ _)).mul (da.up (by omega))).up inc)
      (((low.one _ _).sub cost).up (by omega)) (fun l => by unfold second; ring)
  have l₁ := first_bound (low.one _ _) dr hr1
  have l₂ := second_bound (low.one _ _) one_ne_zero
  have l₃ := first_bound dr (low.one _ _) hr1.symm
  have l₄ := second_bound dr hr
  refine (Pencil.mass_pos T.wt_nn ?_).trans
    ((mass_or T.wt_nn (mass_or T.wt_nn l₁ l₂) (mass_or T.wt_nn l₃ l₄)).trans_eq (by ring))
  rintro i pos ⟨act,e,ret,fail⟩
  by_cases a : 4*τ ≤ freq L (χ i) (first 1 r)
  · exact .inl (.inl ⟨act,e,a⟩)
  by_cases b : 4*τ ≤ freq L (χ i) (second 1 s)
  · exact .inl (.inr ⟨act,e,b⟩)
  by_cases c : 4*τ ≤ freq L (χ i) (first r 1)
  · exact .inr (.inl ⟨act,e,c⟩)
  by_cases f : 4*τ ≤ freq L (χ i) (second r s)
  · exact .inr (.inr ⟨act,e,f⟩)
  have cap := (RayStage.fit big).trans ((P_le_jump 10 _).trans room)
  have rule := (rules p test (hm.inv.mono (by omega)) pos).2
  exact (fail.not_ge (enough_sharp sm big room (opSet_mono _ (by omega) dr)
    (opSet_mono _ (by omega) ds) hr hr1 hs rule e.1 e.2.1 e.2.2.1 ret price
    (le_of_not_ge a) (le_of_not_ge b) (le_of_not_ge c) (le_of_not_ge f))).elim

theorem enough (sm : Sample L d) (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (dr : low omegaK d r) (ds : low omegaK d s) (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1)
    {χ : RatFunc Ground → Fin 4} (rule : QuartetsOn (opSet omegaK D) χ)
    (zero : χ 0 = 3) (var : χ X = 2) (one : χ 1 = 1) (ret : returns χ r s)
    (price : θ+16*τ+7*(P d:ℝ)⁻¹ ≤ 1)
    (f₁ : freq L χ (first 1 r) ≤ 4*τ) (f₂ : freq L χ (second 1 s) ≤ 4*τ)
    (f₃ : freq L χ (first r 1) ≤ 4*τ) (f₄ : freq L χ (second r s) ≤ 4*τ) :
    θ ≤ L.avg (fun l => flag (partners χ r s l)) := by
  exact enough_sharp sm big room dr ds hr hr1 hs rule zero var one ret
    ((le_add_of_nonneg_right (by positivity)).trans price) f₁ f₂ f₃ f₄

theorem four (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (hm : small omegaK d m) (test : T.tests omegaK D)
    (size : (T.expand omegaK D).card ≤ 2*T.core.card) (p : Paint)
    (sm : Sample L d) (A : T.Active → Prop)
    (ex₀ : Excludes T A (m 0) d τ β) (exX : Excludes T A (m X) d τ β)
    (inc : n+2 ≤ d) (dr : C r ∈ opSet omegaK n) (ds : C s ∈ opSet omegaK n)
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hs : s ≠ 1)
    (price : θ+16*τ+7*(P d:ℝ)⁻¹ ≤ 1) :
    mass T.wt (fun i => A i ∧ named T m (jump 10 d) p i ∧
      returns (p.val ∘ T.colors i ∘ m) r s ∧
      L.avg (fun l => flag (partners (p.val ∘ T.colors i ∘ m) r s l)) < θ) ≤ 8*β := by
  exact four_sharp big room hm test size p sm A ex₀ exX inc dr ds hr hr1 hs
    ((le_add_of_nonneg_right (by positivity)).trans price)

#print axioms enough
#print axioms four
#print axioms four_sharp
end ConcreteF.ObliqueFreq

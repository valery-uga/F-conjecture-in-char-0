import ObliqueFreq

/-!
# Active color at a sampled point on the axis

The two endpoint witnesses account for both endpoint colors.
A line test rules out the third color at every positive-weight row.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.Physical (Exit)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.Child.Witness (rename swap10 swap01)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ObliqueFreq
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {d D N : ℕ}
    {a b : Ground} {p : Paint} {i : T.Active} {L : RayLaw.Law Ground} {τ β : ℝ}

structure Sample (L : RayLaw.Law Ground) (d : ℕ) : Prop where
  dep : ∀ l ∈ L.support, C l ∈ opSet omegaK (E (E (P d)))
  atom : ∀ s, L.p s ≤ (P d:ℝ)⁻¹
  aff : ∀ r t : Ground, r ≠ 0 → C r ∈ opSet omegaK (P d) → C t ∈ opSet omegaK (P d) →
    ∀ f : Ground → ℝ, (∀ x, |f x| ≤ 1) →
      |L.avg (fun l => f (r*l+t)) - L.avg f| ≤ (P d:ℝ)⁻¹

theorem sample (big : 100 ≤ d) : ∃ L, Sample L d := by
  obtain ⟨L,dep,atom,aff⟩ := RayLaw.Law.affine omegaK (big.trans (P.grows d))
  exact ⟨L,dep,atom,aff⟩

def Excludes (T : Table Ground) (A : T.Active → Prop) (x : RatFunc Ground)
    (d : ℕ) (τ β : ℝ) :=
  ∀ f : T.Point → ℝ, UnitVector T f →
    (∀ r : Groundˣ, C r.val ∈ opSet omegaK d →
      rootNorm T (shift T (dilation x r) f-f) ≤ (d:ℝ)⁻¹) →
    mass T.wt (fun i => A i ∧ τ ≤ atCore T f i) ≤ β

def named (T : Table Ground) (m : Posn Ground) (N : ℕ) (p : Paint) (i : T.Active) :=
  p.val (T.colors i (m 0)) = 3 ∧ p.val (T.colors i (m X)) = 2 ∧
  p.val (T.colors i (m 1)) = 1 ∧ ¬Exit (plane N) (T.colors i ∘ m) 0 X

theorem named.left (e : named T m N p i) : names T m N 0 (rename p swap10) i := by
  obtain ⟨h0,_,h1,quiet⟩ := e
  simp only [names,map_zero,zero_mul,rename,Equiv.trans_apply,h0,h1]
  refine ⟨by decide,by decide,?_⟩
  intro R hr off eq
  have at0 : T.colors i (m R) = T.colors i (m 0) :=
    p.val.injective ((swap10.val.injective (eq.trans (by decide : (1:Fin 4) = swap10.val 3))).trans h0.symm)
  apply quiet
  refine ⟨_,hr,.inl at0,?_⟩
  rintro ⟨t,ht⟩
  exact off ⟨t,by simpa using ht⟩

theorem named.right (e : named T m N p i) : names T m N 1 (rename p swap01) i := by
  obtain ⟨_,hx,h1,quiet⟩ := e
  simp only [names,map_one,one_mul,rename,Equiv.trans_apply,hx,h1]
  refine ⟨by decide,by decide,?_⟩
  intro R hr off eq
  have atX : T.colors i (m R) = T.colors i (m X) :=
    p.val.injective ((swap01.val.injective (eq.trans (by decide : (1:Fin 4) = swap01.val 2))).trans hx.symm)
  apply quiet
  refine ⟨_,hr,.inr atX,?_⟩
  rintro ⟨t,ht⟩
  exact off ⟨t,by simpa using ht⟩

theorem rules (p : Paint) (test : T.tests omegaK D)
    (hm : small omegaK D m⁻¹) (pos : 0 < T.wt i) :
    LinesOn (opSet omegaK D) (p.val ∘ T.colors i ∘ m) ∧
    QuartetsOn (opSet omegaK D) (p.val ∘ T.colors i ∘ m) := by
  let j := T.inject hm i
  have positive : 0 < Row.density T (T.expand omegaK D) (fun _ => 1) j := by
    simpa only [Row.density,one_pow,mul_one,j,T.inject_wt] using pos
  have a := Row.positive_reading T _ p test (Finset.Subset.refl _) j positive
  have eq : T.χ (T.expand omegaK D) j = T.colors i ∘ m := by
    ext1 R
    unfold j
    rw [T.inject_color,inv_inv]
    rfl
  rwa [eq] at a

theorem split_color {c : Fin 4} (hc : c ≠ 1) :
    flag (c ≠ 0) ≤ flag (swap10.val c = 2) + flag (swap01.val c = 2) := by
  by_cases hz : c = 0
  · rw [hz,flag_false (by simp : ¬(0:Fin 4) ≠ 0)]
    exact add_nonneg (flag_nn _) (flag_nn _)
  have e := (by decide : ∀ c : Fin 4, c ≠ 1 → c ≠ 0 →
      swap10.val c = 2 ∨ swap01.val c = 2) c hc hz
  rcases e with e|e
  · rw [flag_true e]
    exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
  rw [flag_true e]
  exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))

theorem pair_mass (big : 100 ≤ d) (room : jump 10 d ≤ D)
    (hm : small omegaK d m) (test : T.tests omegaK D)
    (size : (T.expand omegaK D).card ≤ 2*T.core.card) (p : Paint)
    (sm : Sample L d) (A : T.Active → Prop)
    (ex₀ : Excludes T A (m 0) d τ β) (exX : Excludes T A (m X) d τ β)
    (ha : a ≠ 0) (da : C a ∈ opSet omegaK d) (db : C b ∈ opSet omegaK d) :
    mass T.wt (fun i => A i ∧ named T m (jump 10 d) p i ∧
      4*τ ≤ L.avg (fun l => flag (p.val (T.colors i (m (C (a*l+b)*X))) ≠ 0))) ≤ 2*β := by
  obtain ⟨f,uf,df,cf⟩ := witness (h:=0) big room hm test size (rename p swap10)
    (.inl rfl) ha da db sm.dep sm.aff
  obtain ⟨g,ug,dg,cg⟩ := witness (h:=1) big room hm test size (rename p swap01)
    (.inr rfl) ha da db sm.dep sm.aff
  simp only [map_zero,zero_mul] at df
  simp only [map_one,one_mul] at dg
  refine (Pencil.mass_pos T.wt_nn ?_).trans
    ((mass_or T.wt_nn (ex₀ f uf df) (exX g ug dg)).trans_eq (by ring))
  rintro i pos ⟨act,e,high⟩
  have cap : 4*jump 2 d+40 ≤ D :=
    (RayStage.fit (big.trans ((jump 2).grows d))).trans
      ((P_le_jump 0 _).trans ((jump_comp (by decide) (by decide : 2 < 10)).trans room))
  have up := (jump 2).grows d
  have lines := (rules p test (hm.inv.mono (by omega)) pos).1
  let c := fun l => p.val (T.colors i (m (C (a*l+b)*X)))
  have no (l) (hl : l ∈ L.support) : c l ≠ 1 := by
    have lim : E (E (P d)) ≤ jump 2 d := Price.budget (Price.budget (P_le_jump 0 _))
    have mem : C (a*l+b)*X ∈ opSet omegaK D := by
      rw [map_add,map_mul]
      exact opSet_mono _ (by omega : jump 2 d+3 ≤ D)
        (opSet_mul (opSet_add (opSet_mul (opSet_mono _ up da) (opSet_mono _ lim (sm.dep l hl)))
          (opSet_mono _ (by omega) db)) (opSet_X _ _))
    intro hc
    apply lines 0 X (a*l+b) 1 0
    · simpa using mem
    · simpa using opSet_X omegaK D
    · simpa using opSet_zero omegaK D
    · simpa [c] using hc
    · simpa using e.2.1
    simpa using e.1
  have bound : L.avg (fun l => flag (c l ≠ 0)) ≤
      L.avg (fun l => flag (swap10.val (c l) = 2)) +
      L.avg (fun l => flag (swap01.val (c l) = 2)) := by
    rw [←L.avg_add]
    exact L.avg_mono fun l hl => split_color (no l hl)
  have left : 1/2*L.avg (fun l => flag (swap10.val (c l) = 2)) ≤ atCore T f i := cf i e.left
  have right : 1/2*L.avg (fun l => flag (swap01.val (c l) = 2)) ≤ atCore T g i := cg i e.right
  have full := high.trans bound
  rcases le_or_gt τ (atCore T f i) with h|h
  · exact .inl ⟨act,h⟩
  exact .inr ⟨act,by linarith only [full,left,right,h]⟩

#print axioms pair_mass
end ConcreteF.ObliqueFreq

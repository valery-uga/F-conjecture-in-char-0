import TagIndex

/-! Construct the required right-hand readings from one regular assignment. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular.Tags
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x r u j : ℕ} (a : Tags T p j)
  (o : Initial.Offer T x) {B : Finset (RatFunc Ground)}

theorem right_coverage (core : Core T) (big : primeP ≤ p) (paid : p ≤ depth 800010)
    (inc : B ⊆ plane p) (au : a.r ≤ u) (ur : jump 20 u ≤ r)
    (room : E (E r) ≤ jump (j+5) a.r)
    (b : Affine T p p r (jump 25 r) (loss (jump 20 u))) :
    mass T.wt (Initial.agrees o B (fun v => a.part v.val) u
      (Positive.pad (siteMap (E.grows r)) b.f)) ≤ 3*allowance := by
  have bad := a.refreshed core big paid au ur room b
  have errors := mass_or T.wt_nn a.supply.cover (mass_or T.wt_nn b.cover bad)
  have bound : loss p ≤ allowance := (Price.loss big).trans (by norm_num [tol,allowance])
  have cost : loss u ≤ highLevel p := WordEst.inv_mono (p100 (big.trans ((jump 200).grows _)))
    ((jump_order (by decide : 200 ≤ 1000) p).trans (a.low.trans au))
  refine (mass_mono T.wt_nn ?_).trans (errors.trans (by linarith only [bound]))
  rintro i ⟨cert,no⟩
  have c := cert.mono inc
  by_cases first : ∃ j, a.high i j
  · right
    by_cases next : ∃ j, highLevel p ≤ atCore T (b.f j) i
    · obtain ⟨j,hj⟩ := next
      let e := siteMap (au.trans (((jump 20).grows _).trans ur))
      by_cases same : e first.choose = j
      · apply False.elim
        apply no
        refine ⟨siteMap (E.grows r) j,?_,?_⟩
        · rw [pad_in]
          exact cost.trans hj
        intro v eq
        exact ⟨c,first,(congrArg (fun q : ↥(sites r) => q.val) same).trans eq⟩
      exact .inr ⟨c,e first.choose,j,same,by rw [pad_in]; exact first.choose_spec,hj⟩
    exact .inl ⟨c,next⟩
  exact .inl ⟨c,first⟩

theorem right_reading (level : 1200 ≤ j) (env : Envelope T) (big : primeP ≤ p) (paid : p ≤ depth 800010)
    (inc : B ⊆ plane p) (au : a.r ≤ u) (limit : u ≤ jump j a.r)
    (width : jump 1200 u ≤ jump 620000 (o.w 0)) (hx : Outer x)
    (linh : isSection h) (small : h ∈ opSet omegaK u) :
    Nonempty (Initial.Reading o B h (fun v => a.part v.val) u) := by
  have old := a.low.trans au
  have high := big.trans (((jump 1000).grows _).trans old)
  have lower := ((jump_order (by decide : 107 ≤ 1000) p).trans old).trans ((jump 20).grows u)
  have cap : jump (25+1110) (jump 20 u) ≤ jump 1200 u :=
    jump_comp (by decide) (by decide)
  have room := width.trans ((o.cost 0).trans (Initial.long hx))
  obtain ⟨r,ur,kr,⟨b⟩⟩ := affine env 25 big le_rfl lower le_rfl (cap.trans room)
  have rbig := high.trans (((jump 20).grows _).trans ur)
  have dep : jump 10 (E r) ≤ jump 25 r :=
    ((jump 10).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide))
  have mid := (kr.trans cap).trans width
  have endAt := ((jump 1200).mono limit).trans
    (jump_comp (by omega : 1200 < (j+5)) (by omega : j < (j+5)))
  have fine : E (E r) ≤ jump (j+5) a.r :=
    ((E_le_jump 10 _).trans dep).trans ((kr.trans cap).trans endAt)
  exact ⟨⟨E r,(jump_order (by decide : 10 ≤ 20) u).trans (ur.trans (E.grows _)),
    dep.trans mid,_,b.reading high ur linh small,
    a.right_coverage o env.charts.core big paid inc au ur fine b⟩⟩

#print axioms right_reading
end ConcreteF.Windows.Regular.Tags

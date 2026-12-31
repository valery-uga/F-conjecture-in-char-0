import GroupStart

/-! Continuation version of TagMatchData. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Bdd Good sec)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b r j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {x y z : Pt Ground}
open ConcreteF.Windows.Observe
open RatFunc (X C)
variable {w n s : ℕ}
open ConcreteF.SecondChart (gT)

theorem full_pair (core : Envelope T) (big : primeP ≤ p) (le : p ≤ u)
    (later : jump 1010 u ≤ b) (np : n+7 ≤ p) (h : Good x y z)
    (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (room : rise K (j+1260) b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ rise K (j+14) r ≤ rise K (j+1260) b ∧
    ∃ f : ↥(sites r) → T.Point → ℝ,
      Family T f (fun i => Observe.tests false false i.val (rise K j (advance5 r)) (loss (advance5 r))) (4*loss b) ∧
      mass T.wt (emptyAt T (bothAt T p (gT h)) f (loss (advance2 (jump 210 u)))) ≤ 144*loss u := by
  have hi := big.trans le
  have ub := ((jump 1010).grows _).trans later
  have inc : n ≤ p := by omega
  obtain ⟨s,bs,ks,⟨aff⟩⟩ := start_affine K core big le later room
  have es := (jump 5).grows b
  have us := ub.trans (es.trans bs)
  obtain ⟨a,ar,kr⟩ := start_row K core.charts.core big le us (ks.trans room)
  have high := hi.trans us
  have r0 := ((jump 160).grows _).trans ar
  have dep : rise K (j+900+280) (E a.r) ≤ rise K (j+1185) a.r :=
    ((rise K _).mono (E_le_jump 0 _)).trans (rise_after K (by omega) (by omega))
  have ndep := dep.trans (rise_order K (by omega : j+1185 ≤ j+1190) _)
  have paid := ((rise K (j+1190)).grows _).trans (kr.trans (ks.trans room))
  have sr := (E.grows _).trans a.low
  have sp := primeP_prime.pos.trans_le (high.trans r0)
  have fam := Positive.Family.relax T a.family
    (mul_nonneg (by norm_num) (pos (high.trans ((jump 160).grows _))).le)
    le_rfl (centered_narrow sp ndep)
  have zero : C (0:Ground) ∈ opSet omegaK (p+4) := by rw [map_zero]; exact opSet_zero _ _
  obtain ⟨d,ad,kd,q,qf,qc⟩ := one_square_tail K (j+900) core.charts big le us a.big a.low ar
    le_rfl (ndep.trans (kr.trans (ks.trans room))) h (hx.mono inc) (hy.mono inc) (hz.mono inc)
    0 zero fam a.cover
  have rp := (E.grows _).trans ad
  have sd := r0.trans rp
  have cap : rise K (j+9+850) d ≤ rise K (j+900) d := rise_order K (by omega) _
  obtain ⟨r,dr,lim,⟨data⟩⟩ := scalar_plan_tail K core.charts (j+9) big le (us.trans sd)
    np h hx hy hz (cap.trans (kd.trans (ndep.trans (kr.trans (ks.trans room)))))
  have d0 := ((jump 160).grows _).trans dr
  have bound := lim.trans cap
  have qr := bound.trans kd
  have rate := qr.trans dep
  have full := (rise_order K (by omega : j+1185 ≤ j+1190) _).trans kr
  have aa := rate.trans full
  have enough : rise K (j+14) r+2 ≤ rise K (j+1190) a.r :=
    (Nat.add_le_add rate (by decide : 2 ≤ 9)).trans
      (rise_prep K ((p100 high).trans r0) (by omega))
  let B := bothAt T p (gT h)
  have sub (i) (e : B i) : Cert (plane p) (T.colors i) := e.1.2
  have c1 : mass T.wt (emptyAt T B q (squareOut u)) ≤ 11*loss u :=
    (mass_mono T.wt_nn (fun _ l => ⟨⟨l.1.1,l.1.1.2,l.1.2.2⟩,l.2⟩)).trans qc
  have c2 : mass T.wt (emptyAt T B a.f (rowLevel u)) ≤ 7*loss u :=
    (mass_mono T.wt_nn (fun _ l => ⟨l.1.1,l.2⟩)).trans a.cover
  have wd := (jump_order (by decide : 130 ≤ 160) s).trans (ar.trans rp)
  obtain ⟨l⟩ := square_piece K hi later (bs.trans ((jump 130).grows s))
    (sr.trans rp) wd d0 bound qf c1
  obtain ⟨v⟩ := base_piece K hi later (bs.trans ((jump 160).grows s))
    sr ar (ad.trans d0) enough (hy.mono (inc.trans (le.trans (us.trans r0)))) a.family c2
  obtain ⟨w⟩ := affine_piece K big le later le_rfl bs (sd.trans d0) aa aff sub
  have rr := ((rise K (j+14)).grows r).trans (aa.trans (ks.trans room))
  exact ⟨r,es.trans (bs.trans (sd.trans d0)),aa.trans ks,
    data.fuse K core.charts.core big le later (bs.trans sd) dr rr (hy.mono inc) (hz.mono inc) sub v w l⟩

#print axioms full_pair
end ConcreteF.Windows.Regular

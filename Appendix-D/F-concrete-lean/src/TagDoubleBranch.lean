import TagDouble

/-! A common place family for constant translations and every single
requested affine direction on a named branch. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites starRate frameSize million)
open ConcreteF.LinearChild (loss top pos)
open ConcreteF.SecondChart (Good Bdd gT sec)
open ConcreteF.Pencil (frame frameRow)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1350000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {u b p n : ℕ} {η : ℝ} {m : Posn Ground}
  {x y z : Pt Ground} {h : RatFunc Ground} {B : T.Active → Prop}

def secondLevel (u : ℕ) := planeOut (jump 140 u)

theorem double_branch (core : Envelope T) (sm : small omegaK actionDepth m)
    (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b) (np : n+7 ≤ p)
    (a : Good x y z) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (inside : ∀ i, B i → bothAt (frame T m) p (gT a) (frameRow T m i))
    (lin : isSection h) (dir : h ∈ opSet omegaK u)
    (he : loss b ≤ η) :
    DoubleDelayed T B h 1105 b (secondLevel u) (45*loss u) η := by
  intro K d bd room
  let q := jump 140 u
  let t := jump 140 d
  let r₀ := planeCost t
  have hi := big.trans le
  have high := hi.trans (later.trans bd)
  have uq := (jump 140).grows u
  have dt := (jump 140).grows d
  have tr : t ≤ r₀ := (jump 155).grows _
  have qt : q ≤ t := (jump 140).mono (later.trans bd)
  have bq : primeP ≤ q := hi.trans uq
  have bt : primeP ≤ t := high.trans dt
  have br := bt.trans tr
  have fee := (WordEst.inv_mono (p100 (hi.trans later)) (bd.trans dt)).trans he
  have bill : H 1100 (rise K 130) r₀ ≤ H 1105 K d := by
    have small : r₀ ≤ jump 156 d := jump_comp (by decide : 155 < 156) (by decide : 140 < 156)
    have first := (H 1100).mono (rise_order K (by decide : 130 ≤ 1100)) r₀
    exact (first.trans (rise_next K (by decide) _)).trans
      (((rise K 1101).mono small).trans ((rise_after K (by decide : 1101 < 1105)
        (by decide : 156 < 1105)).trans_eq (by rw [rise_eq])))
  obtain ⟨s,w,ss,sw,kw,f,hf,cover⟩ := root_branch core sm big le
    ((later.trans bd).trans (dt.trans tr)) np a hx hy hz sub inside le_rfl
    (rise K 130) r₀ le_rfl (bill.trans room)
  have hs := br.trans ss
  have rw' := ss.trans ((E.grows _).trans sw)
  have qw := qt.trans (tr.trans rw')
  have fit : rise K (1+120) w ≤ H 1105 K d :=
    (rise_order K (by decide : 1+120 ≤ 130) _).trans (kw.trans bill)
  obtain ⟨r,wr,kr,g,hg,dg,miss⟩ := LinearChild.translation_tail K core.charts.core 1
    big (le.trans uq) qw le_rfl (WordEst.inv_mono (p100 br) rw') (top br)
    lin (opSet_mono _ uq dir) (fit.trans room)
  have pay : H 0 K r ≤ rise K 1 r := by
    rw [rise_eq]; exact ExplicitCurve.levels_mono (by decide) _ _
  have left := pay.trans (kr.trans (rise_order K (by decide : 121 ≤ 130) _))
  have ar := rw'.trans wr
  have ds := dt.trans (tr.trans ar)
  obtain ⟨fr,prec,rate⟩ := plane_payment bq qt fee
  have seed : q ≤ stage (planeSeed q) := ((jump 130).grows q).trans ((jump 3).grows (planeSeed q))
  have early : p+2 ≤ stage (planeSeed q) :=
    (Nat.add_le_add (le.trans uq) (by decide : 2 ≤ 9)).trans
      ((SecondChart.plus_nine (p100 bq)).trans ((P_le_jump 130 _).trans ((jump 3).grows _)))
  obtain ⟨a1,a2,a3,a4⟩ := plane_values bq
  have nn := (pos br).le
  have pre : loss r₀ ≤ Signed.workPrecision (planeLevel q) (loss q) (starRate (stage (planeSeed q))) η :=
    (le_mul_of_one_le_left nn (by norm_num : (1:ℝ) ≤ 2)).trans prec
  have ep := (WordEst.inv_mono (p100 high) ds).trans
    ((WordEst.inv_mono (p100 (hi.trans later)) bd).trans he)
  obtain ⟨v,rv,kv,out,fh,fc,ex⟩ := scalar_second K core.charts.core (bq.trans seed) early
    (fr.trans ar) (((H 0 K).grows _).trans (left.trans (kw.trans (bill.trans room))))
    hs sw wr le_rfl a3 (WordEst.inv_mono (p100 bq) seed) (top bq) ep nn pre
    (Positive.Family.relax T hf nn le_rfl (fun _ => Finset.union_subset_union
      (Signed.add_mono _ _ left (primeP_prime.pos.trans_le (br.trans rw')) le_rfl)
      (Signed.extMul_mono left)))
    hg (dg.weaken (Finset.Subset.refl _) le_rfl pay (rate.trans
      (le_mul_of_one_le_left (nn.trans rate) (by norm_num))))
  have sv := ((E.grows _).trans sw).trans (wr.trans rv)
  have vp := primeP_prime.pos.trans_le (high.trans (ds.trans rv))
  refine ⟨v,ds.trans rv,kv.trans (left.trans (kw.trans bill)),_,fh.lift sv vp le_rfl le_rfl,
    fc.lift sv vp le_rfl le_rfl,pad_cover _ (fun _ i => i) a4 ?_⟩
  have one : planeLevel q ≤ planeOut u := a1.trans
    (WordEst.inv_mono (p100 (hi.trans ((jump 135).grows _)))
      ((jump_order (by decide : 135 ≤ 140) u).trans ((jump 129).grows q)))
  have slow : loss q ≤ loss u := WordEst.inv_mono (p100 hi) uq
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cover
    (mass_or T.wt_nn miss ex.le)).trans (by unfold loss at slow ⊢; linarith only [slow]))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ k, planeOut u ≤ Signed.atCore T (f k) i
  · obtain ⟨k,hk⟩ := hit
    rcases lt_or_ge (Signed.atCore T g i) (loss (jump 110 q)) with bad|good
    · exact .inr (.inl ⟨sub i on,bad⟩)
    exact .inr (.inr ⟨sub i on,⟨k,one.trans hk⟩,a2.trans good,no⟩)
  exact .inl ⟨on,hit⟩

#print axioms double_branch
end ConcreteF.Windows.Regular

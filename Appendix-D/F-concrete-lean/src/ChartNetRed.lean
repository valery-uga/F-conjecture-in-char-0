import ChartNetDefs
import LocalHesseCRT

/-!
# The matrix parameters have representatives at either net depth

The three depths (initial, base net, plane net) can be in any order.
Only the reductions of the matrix entries at depth one need to agree.
-/

open scoped Classical NumberField
open NumberField
open RationalSections.Rooted
open RationalSections.Blocks.IntegralHesse (general)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.SecondChart

variable {k O R R' B : Type*} [Field k] [CommRing O] [CommRing R]
  [CommRing R'] [CommRing B]
  {L : QuotientLift O k R} {L' : QuotientLift O k R'}
  {π : R →+* B} {π' : R' →+* B}
  {x y z : Pt k}

structure IntegralParams (L : QuotientLift O k R) (x y z : Pt k) : Prop where
  center : ∃ p, L.ReducesPt y p
  mult : ∃ q, L.Reduces (ell y z) q ∧ IsUnit q
  trans : ∃ r, L.Reduces (shift y z) r
  slope : ∃ a, L.Reduces (tauSlope x y z) a ∧ IsUnit a
  intercept : ∃ b, L.Reduces (tauIntercept x y z) b

theorem IntegralParams.transfer [Nontrivial B]
    (h : IntegralParams L x y z) (d : L.DepthLink L' π π') :
    IntegralParams L' x y z := by
  obtain ⟨p,hp⟩ := h.center
  obtain ⟨q,hq,uq⟩ := h.mult
  obtain ⟨r,hr⟩ := h.trans
  obtain ⟨a,ha,ua⟩ := h.slope
  obtain ⟨b,hb⟩ := h.intercept
  refine ⟨⟨(L'.residue y.1,L'.residue y.2),d.transfer hp.1,d.transfer hp.2⟩,
    ⟨_, d.transfer hq, d.unit_transfer hq uq⟩,
    ⟨_, d.transfer hr⟩,
    ⟨_, d.transfer ha, d.unit_transfer ha ua⟩,
    ⟨_, d.transfer hb⟩⟩

theorem integral_draw [Nontrivial R]
    {ζ : O} {M : Mat3 O} {i j l : Hesse} (hz : (L.emb ζ)^2+L.emb ζ+1 = 0)
    (hm : retained (L.red ζ) (L.red.mapMatrix M)) (g : general i j l) :
    let X := drawPt (L.emb ζ) (L.emb.mapMatrix M)
    IntegralParams L (X i) (X j) (X l) := by
  have e : ζ^2+ζ+1 = 0 := by
    apply L.inj
    rwa [map_add,map_add,map_pow,map_one,map_zero]
  have q : (L.red ζ)^2+L.red ζ+1=0 := by
    simpa only [map_pow,map_add,map_one,map_zero] using congrArg L.red e
  obtain ⟨mult,trans,_,slope,intercept⟩ := QuotientLift.reduces_frame q hm g
  exact ⟨⟨_,QuotientLift.reduces_draw hm j⟩,mult,trans,slope,intercept⟩

theorem integral_global {V : Type*} {Q : V → Type*}
    [∀ v, CommRing (Q v)] [∀ v, Nontrivial (Q v)]
    {G : QuotientLift O k (∀ v, Q v)} {Ls : ∀ v, QuotientLift O k (Q v)}
    (same : ∀ v, (Ls v).emb = G.emb) (red : ∀ v b, (Ls v).red b = G.red b v)
    {ζ : O} (hz : (G.emb ζ)^2+G.emb ζ+1 = 0)
    {m : ∀ v, Mat3 (Q v)} {v : V} (hm : retained ((Ls v).red ζ) (m v))
    (t : TripleIndex) :
    let X := globalPt G ζ m
    IntegralParams (Ls v) (X t.val.1) (X t.val.2.1) (X t.val.2.2) := by
  unfold globalPt
  rw [← same v]
  refine integral_draw (L := Ls v) ?_ ?_ t.property
  · rwa [same]
  rw [liftMatrix_red red m v]
  exact hm

def DMatches (L : QuotientLift O k R) (x y z : Pt k) (i : DIndex R) :=
  L.ReducesPt (dParams x y z) ((i.1 : R),i.2)

def AMatches (L : QuotientLift O k R) (y z : Pt k) (i : AIndex R) :=
  L.ReducesPt y i.1 ∧ L.Reduces (ell y z) (i.2.1 : R) ∧ L.Reduces (shift y z) i.2.2

theorem IntegralParams.dIndex (h : IntegralParams L x y z) :
    ∃ i, DMatches L x y z i := by
  obtain ⟨s,hs,us⟩ := h.slope
  obtain ⟨b,hb⟩ := h.trans
  obtain ⟨t,ht⟩ := h.intercept
  exact ⟨(us.unit,s*b+t),hs,(hs.mul hb).add ht⟩

theorem IntegralParams.aIndex (h : IntegralParams L x y z) :
    ∃ i, AMatches L y z i := by
  obtain ⟨p,hp⟩ := h.center
  obtain ⟨q,hq,uq⟩ := h.mult
  obtain ⟨r,hr⟩ := h.trans
  exact ⟨(p,uq.unit,r),hp,hq,hr⟩

section
variable [NumberField k] {P : RationalSections.Localization.PrimeOf k}
    {m t : ℕ} [NeZero m] [NeZero t]
    {S : QuotientLift (𝓞 k) k (CRT.R P m)}
    {T : QuotientLift (𝓞 k) k (CRT.R P t)}

theorem IntegralParams.depth (h : IntegralParams S x y z)
    (same : S.emb = T.emb) (red : S.red = CRT.red P m) (red' : T.red = CRT.red P t) :
    IntegralParams T x y z :=
  h.transfer (CRT.depthLink same red red')
end

variable [Nontrivial R]

theorem DMatches.reduces {i : DIndex R} (q : DMatches L x y z i)
    (h : Good x y z) : L.ReducesPt (dPoint h (dData L i)) (1,0) := by
  have a : L.Reduces ((dData L i).1/(dParams x y z).1) 1 := by
    simpa only [dData,entry,Ring.mul_inverse_cancel _ i.1.isUnit] using
      (L.reduces_lift (i.1 : R)).div q.1 i.1.isUnit
  have b := (L.reduces_lift i.2).sub (a.mul q.2)
  change L.Reduces _ (i.2 - 1*i.2) at b
  rw [one_mul,sub_self] at b
  exact ⟨a,b⟩

/-- All four coefficients of the two displacement forms are zero
in the ring. This conclusion is independent of the point to be moved. -/
theorem AMatches.reduces {i : AIndex R} (q : AMatches L y z i) :
    let p := aData L i
    L.Reduces ((p.1.1-y.1)/ell y z) 0 ∧
    L.Reduces ((p.1.2-y.2+shift y z*(p.1.1-y.1))/ell y z) 0 ∧
    L.Reduces (p.2.1/ell y z-1) 0 ∧
    L.Reduces ((p.2.1/ell y z)*(shift y z-p.2.2)) 0 := by
  have dy : L.Reduces ((aData L i).1.1 - y.1) 0 := by
    simpa only [aData,entry,sub_self] using (L.reduces_lift i.1.1).sub q.1.1
  have da : L.Reduces ((aData L i).1.2-y.2) 0 := by
    simpa only [aData,entry,sub_self] using (L.reduces_lift i.1.2).sub q.1.2
  have beta := da.add (q.2.2.mul dy)
  rw [mul_zero,add_zero] at beta
  have gm : L.Reduces ((aData L i).2.1/ell y z) 1 := by
    simpa only [aData,entry,Ring.mul_inverse_cancel _ i.2.1.isUnit] using
      (L.reduces_lift (i.2.1 : R)).div q.2.1 i.2.1.isUnit
  have dl := gm.mul (q.2.2.sub (L.reduces_lift i.2.2))
  rw [sub_self,mul_zero] at dl
  exact ⟨by simpa only [zero_mul] using dy.div q.2.1 i.2.1.isUnit,
    by simpa only [zero_mul] using beta.div q.2.1 i.2.1.isUnit,
    by simpa only [sub_self] using gm.sub L.reduces_one,dl⟩

#print axioms integral_global
#print axioms IntegralParams.depth
#print axioms IntegralParams.dIndex
#print axioms IntegralParams.aIndex
#print axioms DMatches.reduces
#print axioms AMatches.reduces
end ConcreteF.SecondChart

import FolnerBridgeCert
import LocalEightArrayLines

/-!
# Regular certificates in a finite coefficient plane

On a finite list there is no global line rule available. We color the
complement of the list by zero temporarily and use the incidence-only
pencil lemma. In the usual order of coordinates it implies that three
selected sides are nonconcurrent. Interchanging the coordinates also
gives a tricolored triangle with three different slopes.
-/

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization
  (onGraph across spansGraphs sideFound notThree avoidsGraphs goodTriangles many_graphs)
open ConcreteF.Final ConcreteF.Physical
noncomputable section
namespace ConcreteF.SecondChart

variable {k : Type*} [Field k] {B : Finset (Pt k)}
    {S : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}
    {x y z : Pt k}

structure Colored (B : Finset (Pt k)) (χ : RatFunc k → Fin 4)
    (x y z : Pt k) : Prop where
  mx : x ∈ B
  my : y ∈ B
  mz : z ∈ B
  cx : χ (sec x) = 1
  cy : χ (sec y) = 2
  cz : χ (sec z) = 3

theorem Colored.seen (a : Colored B χ x y z) : seen {sec x,sec y,sec z} χ := by
  rw [seen_three,a.cx,a.cy,a.cz]

theorem Colored.good (a : Colored B χ x y z)
    (inc : B.image sec ⊆ S) (rule : LinesOn S χ)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
    Good x y z := by
  have hm (r) (hr : r ∈ B) : sec r ∈ S := inc (Finset.mem_image_of_mem _ hr)
  refine ⟨hxy,hxz,hyz.symm,?_⟩
  intro h
  have e : sec y + RatFunc.C (ratio x y z) * (sec z - sec y) = sec x := by
    have e1 : ratio x y z * ell y z = x.1 - y.1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hyz.symm)
    have u := congrArg (RatFunc.C : k → RatFunc k) e1
    have v := congrArg (RatFunc.C : k → RatFunc k) h
    simp only [ell,offset,map_zero,map_sub,map_mul] at u v
    simp only [sec,lin]
    linear_combination RatFunc.X * u - v
  have h₀ : sec y + RatFunc.C (0:k) * (sec z - sec y) = sec y := by simp
  have h₁ : sec y + RatFunc.C (1:k) * (sec z - sec y) = sec z := by simp
  apply rule (sec y) (sec z-sec y) (ratio x y z) 0 1
  · rw [e]; exact hm _ a.mx
  · rw [h₀]; exact hm _ a.my
  · rw [h₁]; exact hm _ a.mz
  · rw [e]; exact a.cx
  · rw [h₀]; exact a.cy
  · rw [h₁]; exact a.cz

theorem cert_off (cert : Cert (B.image sec) χ)
    (i : Fin 4) (hi : i ≠ 0) (o u : RatFunc k) :
    ∃ r ∈ B, χ (sec r) = i ∧ ¬runs o u (sec r) := by
  obtain ⟨r,h⟩ := cert
  obtain ⟨c,hc⟩ : ∃ c : Fin 3, c.succ = i := by
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  by_contra! no
  let t := Finset.univ.image (fun a => r (c,a))
  have zero : height t = 0 := by
    apply vanishing (o := o) (u := u)
    intro q hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp (h.mem (c,a))
    rw [← eq]
    exact no p hp (by rw [eq]; exact (h.color (c,a)).trans hc)
  have one : H t = 1 := h.height c
  rw [H,zero,Nat.cast_zero] at one
  exact zero_ne_one one

private def restrict (B : Finset (Pt k)) (χ : RatFunc k → Fin 4)
    (π : Pt k ≃ Pt k) (x : Pt k) :=
  if π.symm x ∈ B then χ (sec (π.symm x)) else 0

private def sendsLines (π : Pt k ≃ Pt k) :=
  ∀ u : Pt k, ∃ o v : RatFunc k, ∀ x, onGraph u (π x) →
    sec x = o + RatFunc.C (π x).2 * v

private theorem id_lines : sendsLines (Equiv.refl (Pt k)) := by
  intro u
  refine ⟨RatFunc.C u.1 * RatFunc.X,RatFunc.C u.2 * RatFunc.X + 1,?_⟩
  intro x hx
  change x.1 = _ + _*x.2 at hx
  change sec x = _ + RatFunc.C x.2 * _
  rw [sec,lin,hx,map_add,map_mul]
  ring

private theorem swap_lines : sendsLines (Equiv.prodComm k k) := by
  intro u
  refine ⟨RatFunc.C u.1,RatFunc.X + RatFunc.C u.2,?_⟩
  intro x hx
  change x.2 = _ + _*x.1 at hx
  change sec x = _ + RatFunc.C x.1 * _
  rw [sec,lin,hx,map_add,map_mul]
  ring

private theorem actual {π : Pt k ≃ Pt k} {p : Pt k} {i : Fin 4}
    (hi : i ≠ 0) (hc : restrict B χ π p = i) :
    π.symm p ∈ B ∧ χ (sec (π.symm p)) = i := by
  unfold restrict at hc
  split at hc
  · exact ⟨by assumption,hc⟩
  · exact (hi hc.symm).elim

private theorem span_for {π : Pt k ≃ Pt k} (lp : sendsLines π)
    (cert : Cert (B.image sec) χ) (inc : B.image sec ⊆ S) (rule : LinesOn S χ)
    {G : Pt k → Prop}
    (side : ∀ x y z, Colored B χ x y z → sideFound G (π x) (π y) (π z)) :
    spansGraphs G := by
  let f := restrict B χ π
  have av : avoidsGraphs f := by
    intro i hi u
    obtain ⟨o,v,l⟩ := lp u
    obtain ⟨r,hr,c,h⟩ := cert_off cert i hi o v
    refine ⟨π r,?_,fun t => h ⟨_,l r t⟩⟩
    simp only [f,restrict,Equiv.symm_apply_apply,if_pos hr,c]
  have nt : notThree f := by
    intro u a b c ha hb hc i j l
    obtain ⟨o,v,m⟩ := lp u
    have e (r : Pt k) (hr : onGraph u r) :
        o + RatFunc.C r.2*v = sec (π.symm r) := by
      simpa only [Equiv.apply_symm_apply] using
        (m (π.symm r) (by simpa only [Equiv.apply_symm_apply] using hr)).symm
    obtain ⟨ma,ca⟩ := actual (by decide : (1 : Fin 4) ≠ 0) ha
    obtain ⟨mb,cb⟩ := actual (by decide : (2 : Fin 4) ≠ 0) hb
    obtain ⟨mc,cc⟩ := actual (by decide : (3 : Fin 4) ≠ 0) hc
    apply rule o v a.2 b.2 c.2
    · rw [e a i]; exact inc (Finset.mem_image_of_mem _ ma)
    · rw [e b j]; exact inc (Finset.mem_image_of_mem _ mb)
    · rw [e c l]; exact inc (Finset.mem_image_of_mem _ mc)
    · rw [e a i]; exact ca
    · rw [e b j]; exact cb
    · rw [e c l]; exact cc
  apply many_graphs av nt
  intro a b c ha hb hc
  obtain ⟨ma,ca⟩ := actual (by decide : (1 : Fin 4) ≠ 0) ha
  obtain ⟨mb,cb⟩ := actual (by decide : (2 : Fin 4) ≠ 0) hb
  obtain ⟨mc,cc⟩ := actual (by decide : (3 : Fin 4) ≠ 0) hc
  simpa only [Equiv.apply_symm_apply] using
    side _ _ _ ⟨ma,mb,mc,ca,cb,cc⟩

/-- A side is represented by u=(intercept,slope) for the graph
b=u₁+u₂a in the plane of coefficients (a,b). -/
def OnGraph (u x : Pt k) := x.2 = u.1 + u.2 * x.1

def Side (u x y z : Pt k) :=
  (OnGraph u x ∧ OnGraph u y) ∨ (OnGraph u x ∧ OnGraph u z) ∨
    (OnGraph u y ∧ OnGraph u z)

theorem nonconcurrent (cert : Cert (B.image sec) χ)
    (inc : B.image sec ⊆ S) (rule : LinesOn S χ)
    {G : Pt k → Prop}
    (side : ∀ x y z, Colored B χ x y z → ∃ u, G u ∧ Side u x y z) :
    ∃ u v w : Pt k, G u ∧ G v ∧ G w ∧ det u v w ≠ 0 := by
  have sp := span_for swap_lines cert inc rule (G := G) side
  obtain ⟨u,v,w,a,b,c,ne⟩ := sp
  refine ⟨u,v,w,a,b,c,?_⟩
  rw [show det u v w = across u v w by unfold det across; ring]
  exact ne

theorem cert_distinct (cert : Cert (B.image sec) χ)
    (inc : B.image sec ⊆ S) (rule : LinesOn S χ) :
    ∃ x y z, Colored B χ x y z ∧ Good x y z := by
  by_contra! none
  let G := fun u : Pt k => u.2 = 0
  have sp : spansGraphs G := by
    apply span_for id_lines cert inc rule
    intro x y z c
    by_cases xy : x.1 = y.1
    · exact ⟨(x.1,0),rfl,.inl ⟨by change x.1 = x.1 + 0*x.2; ring,
        by change y.1 = x.1 + 0*y.2; rw [xy]; ring⟩⟩
    by_cases xz : x.1 = z.1
    · exact ⟨(x.1,0),rfl,.inr (.inl ⟨by change x.1 = x.1 + 0*x.2; ring,
        by change z.1 = x.1 + 0*z.2; rw [xz]; ring⟩)⟩
    by_cases yz : y.1 = z.1
    · exact ⟨(y.1,0),rfl,.inr (.inr ⟨by change y.1 = y.1 + 0*y.2; ring,
        by change z.1 = y.1 + 0*z.2; rw [yz]; ring⟩)⟩
    exact (none x y z c (c.good inc rule xy xz yz)).elim
  obtain ⟨u,v,w,hu,hv,hw,e⟩ := sp
  change u.2 = 0 at hu
  change v.2 = 0 at hv
  change w.2 = 0 at hw
  exact e (by simp [across,hu,hv,hw])

#print axioms Colored.good
#print axioms cert_off
#print axioms nonconcurrent
#print axioms cert_distinct
end ConcreteF.SecondChart

import FlatWrong

/-!
# Confinement of a side in an arbitrary bounded chart

Two representatives of each endpoint color suffice to form the four
points on the disputed side. The absence condition is read in the new
chart, while all witness functions and all original weights remain on T.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.SecondChart (sec seen_three)
open ExplicitCurve (H Size count)
noncomputable section
namespace ConcreteF.Windows.FrameSide
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u n D : ℕ} {m : Posn Ground}
    {x y z : RatFunc Ground} {χ : RatFunc Ground → Fin 4}

def event (T : Table Ground) (m : Posn Ground) (x y z : RatFunc Ground) (u D : ℕ) (i : T.Active) :=
  seen {x,y,z} (T.colors i ∘ m) ∧ Doubles (plane u) (T.colors i ∘ m) ∧
  ¬ Exit (plane D) (T.colors i ∘ m) y z

def atIndex (T : Table Ground) (m : Posn Ground) (x y z : RatFunc Ground) (u D : ℕ)
    (s : Two.Index u) (i : T.Active) :=
  let ψ := T.colors i ∘ m
  event T m x y z u D i ∧
  s.1.val (ψ x) = 1 ∧ s.1.val (ψ y) = 2 ∧ s.1.val (ψ z) = 3 ∧
  sec s.2.2.1.val ≠ y ∧ sec s.2.2.2.val ≠ z ∧
  ψ (sec s.2.2.1.val) = ψ y ∧ ψ (sec s.2.2.2.val) = ψ z

theorem extra (c : χ y ≠ 0) (e : Doubles (plane u) χ) :
    ∃ s : ↥(points u), sec s.val ≠ y ∧ χ (sec s.val) = χ y := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, i.succ = χ y := by
    have q : ∀ a : Fin 4, a ≠ 0 → ∃ i : Fin 3, i.succ = a := by decide
    exact q _ c
  obtain ⟨a,ma,b,mb,ne,ca,cb⟩ := e i
  obtain ⟨r,mr,ar⟩ := Finset.mem_image.mp ma
  obtain ⟨s,ms,bs⟩ := Finset.mem_image.mp mb
  by_cases ay : a = y
  · exact ⟨⟨s,ms⟩,bs.trans_ne (ne.symm.trans_eq ay),(congrArg χ bs).trans (cb.trans hi)⟩
  exact ⟨⟨r,mr⟩,ar.trans_ne ay,(congrArg χ ar).trans (ca.trans hi)⟩

theorem pick {i : T.Active} (e : event T m x y z u D i) :
    ∃ s, atIndex T m x y z u D s i := by
  have names := seen_three.mp e.1
  obtain ⟨tr,cy,cz⟩ := (by decide +kernel : ∀ a b c : Fin 4,
    ({a,b,c} : Finset (Fin 4)) = {1,2,3} → tricolor a b c ∧ b ≠ 0 ∧ c ≠ 0) _ _ _ names
  obtain ⟨f,a,b,c⟩ := Row.star_repaint _ _ _ tr
  obtain ⟨v,y1,y2⟩ := extra cy e.2.1
  obtain ⟨w,z1,z2⟩ := extra cz e.2.1
  exact ⟨(f,v,v,w),e,a,b,c,y1,z1,y2,z2⟩

theorem confined {i : T.Active} (e : event T m x y z u D i) {R : RatFunc Ground}
    (h : R ∈ plane D) (c : T.colors i (m R) = T.colors i (m y) ∨
      T.colors i (m R) = T.colors i (m z)) :
    runs y (z-y) R := by
  by_contra no
  exact e.2.2 ⟨R,h,c,no⟩

theorem named (hm : small omegaK u m)
    (mx : x ∈ plane u) (my : y ∈ plane u) (mz : z ∈ plane u)
    (off : ¬runs y (z-y) x) (lim : u+u+n+17 ≤ D)
    (s : Two.Index u) (live : ∃ i, atIndex T m x y z u D s i) :
    ∃ a b, Nonempty (Confine.Data T (atIndex T m x y z u D s) (u+u+6) n
      (m y) (m z - m y) a b) := by
  obtain ⟨o,g,_,_,nz,eq⟩ := hm.plane
  obtain ⟨i,e,_,_,_,nv,nw,cv,cw⟩ := live
  have mv : sec s.2.2.1.val ∈ plane u := Finset.mem_image_of_mem _ s.2.2.1.property
  have mw : sec s.2.2.2.val ∈ plane u := Finset.mem_image_of_mem _ s.2.2.2.property
  have inside {r} (hr : r ∈ plane u) := (eq r).mpr (plane_linear _ _ hr)
  have short {r} (hr : r ∈ plane u) := image_depth hm (Finset.mem_image_of_mem m hr)
  let a := ![m y,m (sec s.2.2.1.val)]
  let b := ![m z,m (sec s.2.2.2.val)]
  have le : u ≤ D := by omega
  refine ⟨a,b,⟨⟨m x,o,g,s.1,nz,mt hm.line_iff.mp off,?_,?_,
    m.injective.ne nv.symm,m.injective.ne nw.symm,inside mx,?_,?_,short mx,?_,?_,
    fun _ h => h.2.1,?_,?_,?_⟩⟩⟩
  · intro j; fin_cases j
    · exact base_runs _ _
    exact hm.line_iff.mpr (confined e (plane_mono le mv) (.inl cv))
  · intro j; fin_cases j
    · exact last_runs _ _
    exact hm.line_iff.mpr (confined e (plane_mono le mw) (.inr cw))
  · intro j; fin_cases j; exact inside my; exact inside mv
  · intro j; fin_cases j; exact inside mz; exact inside mw
  · intro j; fin_cases j; exact short my; exact short mv
  · intro j; fin_cases j; exact short mz; exact short mw
  · rintro _ ⟨_,_,hy,_,_,_,a,_⟩ j
    fin_cases j; exact hy; exact (congrArg s.1.val a).trans hy
  · rintro _ ⟨_,_,_,hz,_,_,_,b⟩ j
    fin_cases j; exact hz; exact (congrArg s.1.val b).trans hz
  rintro l ⟨ev,_,hy,hz,_⟩ R d frame col
  have inv := inverse_depth hm eq R (Finset.mem_filter.mpr ⟨d,frame⟩)
  have R' : m (m⁻¹ R) = R := m.apply_symm_apply R
  have a := col.imp (fun f => s.1.val.injective (f.trans hy.symm))
    (fun f => s.1.val.injective (f.trans hz.symm))
  rw [← R']
  exact hm.line_iff.mpr (confined ev (plane_mono lim inv) (by rw [R']; exact a))

#print axioms named
end ConcreteF.Windows.FrameSide

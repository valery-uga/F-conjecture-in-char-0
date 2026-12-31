import ConfineCollect

/-!
# A common joint witness on the actual confined placements

The two endpoint names, the other color, and their three additional
representatives run over a bounded list. The input to this theorem
may have any further restrictions, including the odd Hesse condition.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (H P E Size count)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.SecondChart (sec Bdd Good)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
noncomputable section
namespace ConcreteF.Windows.Support
set_option maxHeartbeats 1350000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {D u n A : ℕ} {x y z : Pt Ground} {β η : ℝ}
    {F : T.Active → Prop}

def colors (x y z : Pt Ground) (χ : RatFunc Ground → Fin 4) (p : Paint) :=
  p.val (χ (sec x)) = 1 ∧ p.val (χ (sec y)) = 2 ∧ p.val (χ (sec z)) = 3

def available (x y z : Pt Ground) (D n : ℕ) (χ : RatFunc Ground → Fin 4) :=
  seen {sec x,sec y,sec z} χ ∧ confined n y z χ ∧ ∃ s, Extra D x y z χ s

def assigned (T : Table Ground) (F : T.Active → Prop) (x y z : Pt Ground)
    (D : ℕ) (s : Two.Index D) (i : T.Active) :=
  0 < T.wt i ∧ F i ∧ colors x y z (T.colors i) s.1 ∧
    Extra D x y z (T.colors i) (s.2.1.val,s.2.2.1.val,s.2.2.2.val)

theorem choose_color {χ : RatFunc Ground → Fin 4} (tri : seen {sec x,sec y,sec z} χ) :
    ∃ p, colors x y z χ p :=
  Row.star_repaint _ _ _ ((by decide +kernel : ∀ a b c : Fin 4,
    ({a,b,c} : Finset (Fin 4)) = {1,2,3} → TriEnergy.tricolor a b c) _ _ _ (SecondChart.seen_three.mp tri))

theorem choose_index (ok : ∀ i, F i → available x y z D n (T.colors i)) (j : T.Active)
    (positive : 0 < T.wt j) (e : F j) : ∃ s, assigned T F x y z D s j := by
  obtain ⟨tri,_,⟨q,more⟩⟩ := ok j e
  obtain ⟨p,named⟩ := choose_color tri
  exact ⟨(p,⟨q.1,more.mx⟩,⟨q.2.1,more.my⟩,⟨q.2.2,more.mz⟩),positive,e,named,more⟩

theorem linear (x : Pt Ground) : sec x ∈ sectionPlane 0 1 :=
  ⟨sec x,⟨x.1,x.2,rfl⟩,by simp⟩

theorem turn_seen {k : Type*} {a b c : k} {f : k → Fin 4}
    (h : seen {a,b,c} f) : seen {b,c,a} f := by
  rw [show ({b,c,a} : Finset k) = {a,b,c} by ext; simp; tauto]; exact h

theorem configuration (core : Core T) (low : D+2 ≤ u) (high : u ≤ actionDepth)
    (hx : x ∈ points D) (hy : y ∈ points D) (hz : z ∈ points D)
    (ok : ∀ i, F i → available x y z D n (T.colors i)) (s : Two.Index D)
    (live : ∃ i, assigned T F x y z D s i) :
    ∃ a b, Nonempty (Confine.Data T (assigned T F x y z D s) u n
      (sec y) (sec z-sec y) a b) := by
  obtain ⟨i,hi,f,_,e⟩ := live
  have short (v) (h : v ∈ points D) := opSet_mono omegaK low ((mem_points v).mp h).sec_mem
  have act (v) h := opSet_mono _ high (short v h)
  have o := outside core hi (act _ hx) (act _ hy) (act _ hz) (turn_seen (ok i f).1)
  let a := ![sec y,sec s.2.2.1.val]
  let b := ![sec z,sec s.2.2.2.val]
  refine ⟨a,b,⟨⟨sec x,0,1,s.1,one_ne_zero,o,?_,?_,e.ny.symm,e.nz.symm,linear x,
    ?_,?_,short x hx,?_,?_,fun _ h => h.2.2.1.1,?_,?_,?_⟩⟩⟩
  · intro j; fin_cases j
    · exact base_runs _ _
    exact e.left
  · intro j; fin_cases j
    · exact last_runs _ _
    exact e.right
  · intro j; fin_cases j; exact linear _; exact linear _
  · intro j; fin_cases j; exact linear _; exact linear _
  · intro j; fin_cases j; exact short y hy; exact short _ e.my
  · intro j; fin_cases j; exact short z hz; exact short _ e.mz
  · intro j h l
    fin_cases l
    · exact h.2.2.1.2.1
    exact (congrArg s.1.val h.2.2.2.cy).trans h.2.2.1.2.1
  · intro j h l
    fin_cases l
    · exact h.2.2.1.2.2
    exact (congrArg s.1.val h.2.2.2.cz).trans h.2.2.1.2.2
  intro j h q mq line col
  obtain ⟨r,hr,eq⟩ := line
  have rq : q = r := by simpa using eq
  apply (ok j h.2.1).2.1 _ mq (rq.symm ▸ hr)
  exact col.imp (fun t => s.1.val.injective (t.trans h.2.2.1.2.1.symm))
    (fun t => s.1.val.injective (t.trans h.2.2.1.2.2.symm))

theorem populated (D : ℕ) : Nonempty (Two.Index D) := by
  have m : RatFunc.C (0:Ground) ∈ opSet omegaK D := by rw [map_zero]; exact opSet_zero _ _
  let a : ↥(points D) := ⟨(0,0),(mem_points _).mpr ⟨m,m⟩⟩
  exact ⟨(Row.identityPaint,a,a,a)⟩

theorem full_witness (core : Core T) (K : Size)
    (big : primeP ≤ D) (low : D+2 ≤ u) (size : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (few : Fintype.card (Two.Index D) ≤ count A)
    (paid : H 8 K A ≤ n) (cap : n ≤ actionDepth)
    (hx : x ∈ points D) (hy : y ∈ points D) (hz : z ∈ points D)
    (ok : ∀ i, F i → available x y z D n (T.colors i)) :
    ∃ r, A ≤ r ∧ K r ≤ H 8 K A ∧ ∃ g : T.Point → ℝ,
      JointWindow.UnitVector T g ∧ Confine.Joint T g (sites r) (r:ℝ)⁻¹ u (K r) η
        (sec y) (sec z-sec y) ∧
      mass T.wt (fun i => F i ∧ g (row T T.core i) <
        Confine.finalLevel β / Fintype.card (Two.Index D)) ≤
          (Fintype.card (Two.Index D):ℝ)*(6*β) := by
  let _ := populated D
  have ua := (Nat.le_add_right u 5).trans size
  have high := ua.trans (((H 8 K).grows _).trans (paid.trans cap))
  have gu := big.trans ((Nat.le_add_right _ 2).trans low)
  exact Confine.collective K (configuration core low high hx hy hz ok)
    (choose_index ok) gu size hb ht he he1 few core.tests core.expand paid cap

#print axioms configuration
#print axioms full_witness
end ConcreteF.Windows.Support

import WeakExclusion

/-!
# Reducing a missing third representative to two centers on a line

Fix two different points of one color. If every representative of this
color on the longer list lies on their line, a weak side certificate on
the shorter list supplies points of each of the other two colors off
that line. Each spoke from either center can only meet the line at its
own center. This is the input to the two-dilation estimate.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Physical
variable {k : Type*} [Field k] {χ : RatFunc k → Fin 4}
    {B C : Finset (RatFunc k)} {x x' y z h : RatFunc k}
    {o g : RatFunc k} {c d : Fin 4}

def Doubles (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Prop :=
  ∀ i : Fin 3, ∃ x ∈ B, ∃ x' ∈ B, x ≠ x' ∧ χ x = i.succ ∧ χ x' = i.succ

def FullColor (C : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (c : Fin 4) :=
  ∃ q : Fin 3 → RatFunc k, (∀ i, q i ∈ C) ∧ (∀ i, χ (q i) = c) ∧
    H (Finset.univ.image q) = 1

theorem cert_iff_all : Cert C χ ↔ ∀ i : Fin 3, FullColor C χ i.succ := by
  constructor
  · rintro ⟨r,u⟩ i
    exact ⟨fun j => r (i,j), fun _ => u.mem _, fun _ => u.color _, u.height i⟩
  intro h
  choose q m c e using h
  exact ⟨fun j => q j.1 j.2, fun i => m _ _, fun i => c _ _, e⟩

theorem FullColor.of_off (ng : g ≠ 0) (plane : ∀ t ∈ C, t ∈ sectionPlane o g)
    (a : x ∈ C) (b : x' ∈ C) (e : z ∈ C) (ne : x ≠ x')
    (off : ¬runs x (x'-x) z) (ca : χ x = c) (cb : χ x' = c) (ce : χ z = c) :
    FullColor C χ c := by
  let f : Fin 3 → RatFunc k := ![x,x',z]
  have m : ∀ i, f i ∈ C := by intro i; fin_cases i; exact a; exact b; exact e
  refine ⟨f,m,?_,?_⟩
  · intro i; fin_cases i; exact ca; exact cb; exact ce
  have l : height (Finset.univ.image f) ≤ 1 := by
    refine plane_le (o := o) ng ?_
    intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact plane _ (m j)
  have r (i) : f i ∈ Finset.univ.image f := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have a0 : x ∈ Finset.univ.image f := r 0
  have n : height (Finset.univ.image f) ≠ 0 := by
    intro h0
    obtain ⟨v,hv⟩ := collinear a0 h0
    exact off ((same_run (hv x a0) (hv x' (r 1)) ne z).mp (hv z (r 2)))
  rw [H, show height (Finset.univ.image f) = 1 by omega,Nat.cast_one]

theorem Pair.off (e : Pair B χ h c d)
    (s : ∀ r ∈ B, χ r = c → runs x h r) :
    ∃ y ∈ B, χ y = d ∧ ¬runs x h y := by
  obtain ⟨u,hu,v,hv,cu,cv,off⟩ := e
  exact ⟨v,hv,cv,fun q => off ((s u hu cu).symm.trans q)⟩

theorem Spread.off (w : Spread B χ h) (nc : c ≠ 0)
    (s : ∀ r ∈ B, χ r = c → runs x h r) :
    ∃ (p : Paint) (y z : ↥B), p.val c = 1 ∧ p.val (χ y) = 2 ∧ p.val (χ z) = 3 ∧
      ¬runs x h y ∧ ¬runs x h z := by
  have choose {a b : Fin 4} (d : TriEnergy.tricolor c a b)
      (u : Pair B χ h c a) (v : Pair B χ h c b) :
      ∃ (p : Paint) (y z : ↥B), p.val c = 1 ∧ p.val (χ y) = 2 ∧ p.val (χ z) = 3 ∧
        ¬runs x h y ∧ ¬runs x h z := by
    obtain ⟨p,q,r,t⟩ := Row.star_repaint c a b d
    obtain ⟨y,hy,cy,oy⟩ := u.off s
    obtain ⟨z,hz,cz,oz⟩ := v.off s
    exact ⟨p,⟨y,hy⟩,⟨z,hz⟩,q,(congrArg p.val cy).trans r,(congrArg p.val cz).trans t,oy,oz⟩
  fin_cases c
  · exact (nc rfl).elim
  · exact choose (by decide) w.2.2 w.2.1
  · exact choose (by decide) w.2.2.flip w.1
  exact choose (by decide) w.2.1.flip w.1.flip

structure Thin (C : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (p : Paint)
    (x x' y z : RatFunc k) : Prop where
  ne : x ≠ x'
  left : p.val (χ x) = 1
  right : p.val (χ x') = 1
  first : p.val (χ y) = 2
  second : p.val (χ z) = 3
  offY : ¬runs x (x'-x) y
  offZ : ¬runs x (x'-x) z
  onLine : ∀ r ∈ C, p.val (χ r) = 1 → runs x (x'-x) r

theorem thin_of_incomplete (ng : g ≠ 0) (pl : ∀ t ∈ C, t ∈ sectionPlane o g)
    (inc : B ⊆ C) (w : Weak B χ) (two : Doubles B χ) (bad : ¬Cert C χ) :
    ∃ (p : Paint) (x x' y z : ↥B), Thin C χ p x x' y z := by
  obtain ⟨i,missing⟩ := not_forall.mp (mt cert_iff_all.mpr bad)
  obtain ⟨x,hx,x',hx',ne,cx,cx'⟩ := two i
  have onLine : ∀ r ∈ C, χ r = i.succ → runs x (x'-x) r := by
    intro r hr cr
    by_contra off
    exact missing (FullColor.of_off ng pl (inc hx) (inc hx') hr ne off cx cx' cr)
  obtain ⟨p,y,z,pi,py,pz,oy,oz⟩ := (w.spread (x'-x)).off
    (Fin.succ_ne_zero i) (x := x) (fun r hr => onLine r (inc hr))
  exact ⟨p,⟨x,hx⟩,⟨x',hx'⟩,y,z,ne,(congrArg p.val cx).trans pi,
    (congrArg p.val cx').trans pi,py,pz,oy,oz,
    fun r hr cr => onLine r hr (p.val.injective (cr.trans pi.symm))⟩

variable {p : Paint}

theorem Thin.swap (t : Thin C χ p x x' y z) : Thin C χ p x' x y z := by
  have col := same_run (last_runs x x') (base_runs x (x'-x)) t.ne.symm
  exact ⟨t.ne.symm,t.right,t.left,t.first,t.second,mt (col y).mpr t.offY,
    mt (col z).mpr t.offZ,fun r hr q => (col r).mp (t.onLine r hr q)⟩

theorem Thin.lone (t : Thin C χ p x x' y z) (r : RatFunc k) (hr : r ∈ C)
    (ray : runs x (y-x) r ∨ runs x (z-x) r) (blue : p.val (χ r) = 1) : r = x := by
  have row := t.onLine r hr blue
  rcases ray with q|q
  · exact Stars.transverse_intersection t.offY q (base_runs _ _) row (base_runs _ _)
  exact Stars.transverse_intersection t.offZ q (base_runs _ _) row (base_runs _ _)

#print axioms cert_iff_all
#print axioms FullColor.of_off
#print axioms thin_of_incomplete
#print axioms Thin.swap
#print axioms Thin.lone
end ConcreteF.Physical

import ObliqueIntegrate

/-!
# Two finite returns about the endpoints 0 and X

A first return produces the mark r. Returning the pair 1,r about
X then gives the marks (1-s)X+s and (1-s)X+sr. Both sample sets can
be fixed before the choice of the first pair of indices.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TwoCenter (dilation dilation_apply dilation_mul dilation_one)
open ConcreteF.Motions
open ConcreteF.Child (reps rate)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {g : T.Point → ℝ} {m : Posn Ground} {p : Paint}
    {τ δ : ℝ} {n u : ℕ} {o : RatFunc Ground}

structure Sample (T : Table Ground) (g : T.Point → ℝ) (o : RatFunc Ground)
    (τ δ : ℝ) (n : ℕ) where
  v : Fin (reps δ τ) → Groundˣ
  inj : Function.Injective v
  cost : ∀ i l, C (v i * (v l)⁻¹).val ∈ opSet omegaK n
  loss : ∀ F, mass T.wt (fun i => noReturn T F (fun j => dilation o (v j)) i ∧
    τ ≤ atCore T g i) ≤ δ

abbrev Pair (δ τ : ℝ) := Fin (reps δ τ) × Fin (reps δ τ)

def Sample.ratio (s : Sample T g o τ δ n) (j : Pair δ τ) := (s.v j.1*(s.v j.2)⁻¹).val

theorem Sample.nz (s : Sample T g o τ δ n) (j) : s.ratio j ≠ 0 :=
  (s.v j.1*(s.v j.2)⁻¹).ne_zero

theorem Sample.diff (s : Sample T g o τ δ n) {j : Pair δ τ} (ne : j.1 ≠ j.2) :
    s.ratio j ≠ 1 := by
  intro h
  have eq : s.v j.1*(s.v j.2)⁻¹ = 1 := Units.ext h
  exact ne (s.inj (mul_inv_eq_one.mp eq))

def painted (T : Table Ground) (m : Posn Ground) (p : Paint) (i : T.Active) :=
  p.val ∘ T.colors i ∘ m

theorem ret {B : T.Active → Prop} {i : T.Active} (hs : small omegaK u m)
    (s : Sample T g (m o) τ δ n) (bi : B i)
    (e : ¬noReturn T B (fun j => dilation (m o) (s.v j)) i) :
    ∃ j : Pair δ τ, j.1 ≠ j.2 ∧ ∃ i', B i' ∧ ∀ R,
      painted T m p i' R = painted T m p i (o+C (s.ratio j)*(R-o)) := by
  unfold noReturn at e
  push Not at e
  obtain ⟨v,w,ne,r,hr,eq⟩ := e bi
  refine ⟨(v,w),ne,r,hr,?_⟩
  intro R
  change p.val (T.read (row T T.core r) (m R)) = p.val (T.colors i (m _))
  have inv (a : Groundˣ) : (dilation (m o) a)⁻¹ = dilation (m o) a⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [←dilation_mul,inv_mul_cancel,dilation_one]
  rw [←eq,T.read_act,mul_inv_rev,inv_inv,inv,←dilation_mul,dilation_apply,hs.line]
  rfl

def first (T : Table Ground) (m : Posn Ground) (p : Paint) (i : T.Active) :=
  painted T m p i 1 = 1

def both (T : Table Ground) (m : Posn Ground) (p : Paint) (r : Ground) (i : T.Active) :=
  first T m p i ∧ painted T m p i (C r) = 1

theorem one_return {i : T.Active} (hs : small omegaK u m)
    (s : Sample T g (m 0) τ δ n) (bi : first T m p i)
    (e : ¬noReturn T (first T m p) (fun j => dilation (m 0) (s.v j)) i) :
    ∃ j : Pair δ τ, j.1 ≠ j.2 ∧ both T m p (s.ratio j) i := by
  obtain ⟨j,ne,r,hr,eq⟩ := ret (p:=p) hs s bi e
  have h := eq 1
  rw [sub_zero,mul_one,zero_add] at h
  exact ⟨j,ne,bi,h.symm.trans hr⟩

theorem two_return {i : T.Active} {r : Ground} (hs : small omegaK u m)
    (s : Sample T g (m X) τ δ n) (bi : both T m p r i)
    (e : ¬noReturn T (both T m p r) (fun j => dilation (m X) (s.v j)) i) :
    ∃ j : Pair δ τ, j.1 ≠ j.2 ∧ ObliqueFreq.returns (painted T m p i) r (s.ratio j) := by
  obtain ⟨j,ne,v,hv,eq⟩ := ret (p:=p) hs s bi e
  have a := eq 1
  have b := eq (C r)
  rw [show X+C (s.ratio j)*(1-X) = C (1-s.ratio j)*X+C (s.ratio j) by
    rw [map_sub,map_one]; ring] at a
  rw [show X+C (s.ratio j)*(C r-X) = C (1-s.ratio j)*X+C (s.ratio j*r) by
    rw [map_sub,map_one,map_mul]; ring] at b
  exact ⟨j,ne,bi.2,a.symm.trans hv.1,b.symm.trans hv.2⟩

#print axioms two_return
end ConcreteF.Oblique

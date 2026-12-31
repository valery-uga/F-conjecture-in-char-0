import LinearTriangle

/-!
# The only unresolved side of an auxiliary horizontal triangle

The first color return supplies two exits. If there is also an exit
on 0 to X, then all three colors admit a full regular certificate.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.Windows
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {p x D : ℕ}

def last (T : Table Ground) (m : Posn Ground) (p x D : ℕ) (i : T.Active) :=
  triangle T m p i ∧ initialData T m x i ∧ ¬Exit (plane D) (T.colors i ∘ m) 0 X

theorem regular (core : Core T) (big : primeP ≤ p) (le : p ≤ x)
    (hm : small omegaK x m) (lin : isSection (m X-m 0))
    (sh : m X-m 0 ∈ opSet omegaK x)
    (start : jump 125 x ≤ D) (room : jump 7 D ≤ actionDepth) :
    mass T.wt (fun i => triangle T m p i ∧
      ¬Cert (plane (jump 7 D)) (T.colors i ∘ m) ∧ ¬last T m p x D i) ≤ 7*loss x := by
  have xd := ((jump 125).grows _).trans start
  have price := start.trans (((jump 7).grows _).trans room)
  have hi := big.trans le
  have a := prepared core big le hm lin sh price
  have b := (Third.complete core (hi.trans xd) le_rfl room (hm.mono xd)).trans
    (WordEst.inv_mono (Regular.p100 hi) xd)
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn a b).trans_eq (by unfold loss; ring))
  rintro i ⟨hit,bad,no⟩
  by_cases marks : initialData T m x i
  · have exit : Exit (plane D) (T.colors i ∘ m) 0 X :=
      Classical.byContradiction fun e => no ⟨hit,marks,e⟩
    have inc := plane_mono ((jump_order (by decide : 124 ≤ 125) _).trans start)
    obtain ⟨z,o,x⟩ := Child.X_points D
    exact .inr ⟨⟨0,1,X,z,o,x,hit.2,(Child.off_exit marks.1.1).mono inc,exit,
      marks.1.2.mono inc⟩,marks.2.mono (plane_mono start),bad⟩
  exact .inl ⟨hit,marks⟩

theorem from_last (core : Core T) (big : primeP ≤ p) (le : p ≤ x)
    (hm : small omegaK x m) (lin : isSection (m X-m 0))
    (sh : m X-m 0 ∈ opSet omegaK x)
    (start : jump 125 x ≤ D) (room : jump 7 D ≤ actionDepth)
    (unfinished : mass T.wt (last T m p x D) ≤ loss x) :
    mass T.wt (fun i => triangle T m p i ∧ ¬Cert (plane (jump 7 D)) (T.colors i ∘ m)) ≤
      8*loss x := by
  have e := regular core big le hm lin sh start room
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn e unfinished).trans_eq (by ring))
  rintro i ⟨hit,no⟩
  by_cases h : last T m p x D i
  · exact .inr h
  exact .inl ⟨hit,no,h⟩

#print axioms from_last
end ConcreteF.LinearChild

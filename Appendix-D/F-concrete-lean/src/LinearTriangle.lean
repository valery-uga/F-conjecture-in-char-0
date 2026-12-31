import LinearReturn

/-!
# The first two exits of a horizontal triangle on a regular parent

The mark 1+sX in normalized coordinates is simultaneously off the
sides joining 1 to 0 and 1 to X. The original return is along the
linear direction joining the images of 0 and X.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.Windows
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {p x u : ℕ}
    {χ : RatFunc Ground → Fin 4} {s : Ground}

theorem shifted (hm : small omegaK x m) (s : Ground) :
    m (1+C s*X) = m 1+C s*(m X - m 0) := by
  obtain ⟨a,b,r,t,_,_,_,_,formula⟩ := hm
  simp only [formula,map_add,map_mul,sub_const,map_one,map_zero]
  ring

theorem unchanging (s : Ground) :
    sub (1:Groundˣ) 1 (1+C s*X) = (1+C s*X)+C s := by
  simp only [map_add,map_mul,sub_const,sub_var,Units.val_one,map_one]
  ring

theorem outside (ne : s ≠ 0) :
    Child.nonconstant (1+C s*X) ∧ ¬runs (1:RatFunc Ground) (X-1) (1+C s*X) := by
  have nz : C s ≠ 0 := (map_ne_zero _).mpr ne
  constructor
  · rintro ⟨a,q⟩
    have eq := congrArg (sub (1:Groundˣ) 1) q
    rw [unchanging,sub_const,q] at eq
    exact nz (add_eq_left.mp eq)
  rintro ⟨t,e⟩
  have f := congrArg (sub (1:Groundˣ) 1) e
  rw [unchanging] at f
  simp only [map_add,map_mul,map_one,map_sub,sub_const,sub_var,Units.val_one,one_mul] at f
  have z : C s = C t := by linear_combination f-e
  apply nz
  rw [←z] at e
  linear_combination e

theorem markers (hm : small omegaK x m) (r : Return χ (m 1) (m X-m 0) u) :
    Child.off (χ ∘ m) u ∧ Exit (plane u) (χ ∘ m) 1 X := by
  obtain ⟨s,nz,mem,hit⟩ := r
  rw [←shifted hm] at hit
  have o : C (1:Ground) ∈ opSet omegaK u := by rw [map_one]; exact opSet_one _ _
  have sh : 1+C s*X ∈ plane u :=
    Finset.mem_image.mpr ⟨(s,1),(mem_points _).mpr ⟨mem,o⟩,by simp [SecondChart.sec,lin,add_comm]⟩
  have no := outside nz
  exact ⟨⟨_,sh,no.1,.inr hit⟩,⟨_,sh,.inl hit,no.2⟩⟩

def twoExits (χ : RatFunc Ground → Fin 4) (u : ℕ) :=
  Child.off χ u ∧ Exit (plane u) χ 1 X

theorem exits (core : Core T) (big : primeP ≤ p) (le : p ≤ x)
    (hm : small omegaK x m) (lin : isSection (m X-m 0))
    (sh : m X-m 0 ∈ opSet omegaK x) (room : jump 124 x ≤ actionDepth) :
    mass T.wt (fun i => Cert (plane p) (T.colors i) ∧
      ¬twoExits (T.colors i ∘ m) (jump 124 x)) ≤ 5*loss x :=
  (mass_mono T.wt_nn (fun _ i => ⟨i.1,fun r => i.2 (markers hm r)⟩)).trans
    (returns core big le lin sh room (m 1))

def triangle (T : Table Ground) (m : Posn Ground) (p : ℕ) (i : T.Active) :=
  Cert (plane p) (T.colors i) ∧ seen {0,1,X} (T.colors i ∘ m)

def initialData (T : Table Ground) (m : Posn Ground) (x : ℕ) (i : T.Active) :=
  twoExits (T.colors i ∘ m) (jump 124 x) ∧
  Doubles (plane (jump 125 x)) (T.colors i ∘ m)

theorem prepared (core : Core T) (big : primeP ≤ p) (le : p ≤ x)
    (hm : small omegaK x m) (lin : isSection (m X-m 0))
    (sh : m X-m 0 ∈ opSet omegaK x) (room : jump 125 x ≤ actionDepth) :
    mass T.wt (fun i => triangle T m p i ∧ ¬initialData T m x i) ≤ 6*loss x := by
  have first := exits core big le hm lin sh ((jump_order (by decide) _).trans room)
  have high := big.trans le
  have grow := (jump 124).grows x
  have price : jump 28 (jump 124 x) ≤ jump 125 x := jump_comp (by decide) (by decide)
  have second := (Two.from_marker core (high.trans grow) (hm.mono grow) (price.trans room)).trans
    (WordEst.inv_mono (Regular.p100 high) grow)
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn first second).trans_eq (by unfold loss; ring))
  rintro i ⟨⟨cert,tri⟩,bad⟩
  by_cases a : twoExits (T.colors i ∘ m) (jump 124 x)
  · exact .inr ⟨tri,a.1,fun d => bad ⟨a,d.mono (plane_mono price)⟩⟩
  exact .inl ⟨cert,a⟩

#print axioms prepared
end ConcreteF.LinearChild

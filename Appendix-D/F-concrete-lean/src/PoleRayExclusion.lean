import PoleMarch
import PoleWitness
import PencilNine

/-!
# The ray obstruction on active rows

The test at the original pole and the two paths are fixed before
examining any row. The base estimate supplies one clear translated pole
for each path. It need not supply the same pole for the two paths.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Compactness
open ExplicitCurve (E P)
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole.Ray

set_option maxHeartbeats 1000000
set_option maxRecDepth 4100
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {p : Paint} {b d a u : ℕ}
variable {y y' z c q h t g : Ground}

def name (T : Table Ground) (m : Posn Ground) (p : Paint) (i : T.Active) :=
  p.val ∘ T.colors i ∘ m

def originDepth (u b : ℕ) := b+15+(count u+1)*(b+14)

def initial (T : Table Ground) (m : Posn Ground) (p : Paint) (u b a : ℕ)
    (y y' z c : Ground) (i : T.Active) :=
  Child.Witness.event T m (E (P a)) p i ∧
    name T m p i (C z) = 3 ∧ name T m p i (C y) = 2 ∧ name T m p i (C y') = 2 ∧
    free (name T m p i) omegaK (originDepth u b) c

def differs (T : Table Ground) (m : Posn Ground) (p : Paint) (z c q h t : Ground)
    (i : T.Active) :=
  name T m p i (point z c q h) ≠ name T m p i (point z c q t)

theorem one_path (hu : 2048 ≤ u) (ua : u ≤ a) (ha : 3*count u ≤ a)
    (ba : b+13 ≤ a) (cap : count u ≤ b) (bd : b+15 ≤ d)
    (hm : small omegaK a m) (mi : small omegaK d m⁻¹)
    (hd : E (P a) ≤ d) (test : T.tests omegaK d)
    (volume : (T.expand omegaK d).card ≤ 2*T.core.card)
    (data : Data omegaK b y y' z c q h) (nd : y'-y ≠ 0)
    (ht : low omegaK b t) (ok : valid y z q h t (y'-y) (count u)) (p : Paint) :
    mass T.wt (fun i => initial T m p u b a y y' z c i ∧ differs T m p z c q h t i) ≤ (u:ℝ)⁻¹ := by
  let L := list q h t (y'-y) (count u)
  have cost (i) : C (L i) ∈ opSet omegaK (b+6) := data.shift ht (i.isLt.trans_le cap)
  have many := on_active hu ua ha (show (b+6)+7 ≤ a from ba) hm hd test volume
    (data.pole.up (by omega : b ≤ b+6)) cost (offsets_inj ok nd) (offsets_ne ok) p (b+15)
  refine (Pencil.mass_pos T.wt_nn ?_).trans many
  rintro i pos ⟨⟨ev,hz,hy,hy',orig⟩,bad⟩
  refine ⟨ev,orig,?_⟩
  intro j cleared
  exact bad (path data ht ok nd cap (at_chart p test mi pos) bd hz hy hy'
    (orig.mono (Nat.le_add_right _ _)) j cleared)

theorem two_paths (hu : 2048 ≤ u) (ua : u ≤ a) (ha : 3*count u ≤ a)
    (ba : b+13 ≤ a) (cap : count u ≤ b) (space : radius (count u) ≤ b) (bd : b+15 ≤ d)
    (hm : small omegaK a m) (mi : small omegaK d m⁻¹)
    (hd : E (P a) ≤ d) (test : T.tests omegaK d)
    (volume : (T.expand omegaK d).card ≤ 2*T.core.card)
    (data : Data omegaK b y y' z c q h) (nd : y'-y ≠ 0)
    (mg : low omegaK b g) (hh : h ≠ 0) (hg : g ≠ 0) (p : Paint) :
    mass T.wt (fun i => initial T m p u b a y y' z c i ∧ differs T m p z c q h g i) ≤
      2*(u:ℝ)⁻¹ := by
  obtain ⟨t,mt,first,second⟩ := joint y z q h g (y'-y) omegaK (count u) hh hg nd
  have ht : low omegaK b t := opSet_mono _ space mt
  have left := one_path hu ua ha ba cap bd hm mi hd test volume data nd ht first p
  have right := one_path hu ua ha ba cap bd hm mi hd test volume
    { data with start := mg } nd ht second p
  rw [two_mul]
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn left right)
  rintro i ⟨present,unequal⟩
  by_cases r : differs T m p z c q h t i
  · exact .inl ⟨present,r⟩
  exact .inr ⟨present,fun eq => unequal ((not_not.mp r).trans eq.symm)⟩

#print axioms two_paths
end ConcreteF.ManyPole.Ray

import FolnerBridgeCert
import FolnerTableRows

/-!
# Transport of actual certificates on the rows of a finite table

The base approximation only needs the color of t to agree. In the second
approximation the nine current witnesses are used. The intermediate row
already has a valid outgoing position for the second map because both
the first and the composite translate are valid at the child row.
-/
open Finset
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Physical

variable {k : Type*} [Field k] {T : Table k} {w : k} {d n : ℕ}
  {x y z : Pt k} {i : T.Active} {g : Posn k}

def bt (h : Good x y z) : Posn k := timesX * (dT h).toEquiv

theorem chart_factor (h : Good x y z) : gT h = aT h * bt h := by
  rw [factor_perm,mul_assoc]
  rfl

structure Ready (w : k) (d : ℕ) (h : Good x y z) : Prop where
  total : small w d (gT h)
  middle : small w d (aT h)
  base : small w d (bt h)

variable {h : Good x y z}

theorem ready (h : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    (hd : n+11 ≤ d) : Ready w d h :=
  ⟨(small_gT h hx hy hz).mono (by omega),
    (small_aT h hy hz).mono (by omega),
    ((small_timesX w 0).mul (small_dT h hx hy hz)).mono (by omega)⟩

theorem forward_colors (hs : g*i.1.val ∈ T.core) :
    T.colors (T.shuffle g i) = T.colors i ∘ ⇑(g⁻¹) := by
  funext r
  unfold Table.colors
  rw [T.shuffle_position_of_mem hs,T.shuffle_row]
  exact T.read_act g (i.1.val,i.2) r

theorem inverse_colors (hg : small w d g) (hs : i.1.val ∈ T.safeIn w d) :
    T.colors (T.back g i) = T.colors i ∘ g :=
  funext (T.back_colors hg hs)

theorem Ready.factor (r : Ready w d h) (hs : i.1.val ∈ T.safeIn w d) :
    T.back (aT h) i = T.shuffle (bt h) (T.back (gT h) i) :=
  T.back_factor r.total r.middle (chart_factor h) hs

theorem Ready.child (r : Ready w d h) (hs : i.1.val ∈ T.safeIn w d)
    (ord : Ordered (T.colors i) x y z)
    {B : Finset (RatFunc k)} (reg : Cert B (T.colors i ∘ gT h)) :
    horizontal B (T.colors (T.back (gT h) i)) := by
  rw [inverse_colors r.total hs]
  exact ⟨ord.normalized,reg⟩

theorem Ready.middle_cert (r : Ready w d h) (hs : i.1.val ∈ T.safeIn w d)
    {B B' : Finset (RatFunc k)} (reg : Cert B (T.colors i))
    (inc : ∀ p ∈ B, (aT h)⁻¹ p ∈ B') :
    Cert B' (T.colors (T.back (aT h) i)) := by
  rw [inverse_colors r.middle hs]
  exact reg.pull r.middle inc

theorem Ready.base_color (r : Ready w d h) (hs : i.1.val ∈ T.safeOut w d)
    {D : RatFunc k ≃ₐ[k] RatFunc k}
    (tri : seen {0,1,RatFunc.X} (T.colors i))
    (agree : T.colors i ((dT h).symm (D RatFunc.X)) = T.colors i RatFunc.X) :
    seen (refSet D) (T.colors (T.shuffle (bt h) i)) := by
  let χ := T.colors i ∘ (gT h).symm
  have child : χ ∘ gT h = T.colors i := funext fun q =>
    congrArg (T.colors i) ((gT h).symm_apply_apply q)
  have mid : χ ∘ aT h = T.colors (T.shuffle (bt h) i) := by
    rw [forward_colors (Table.safeOut_stays r.base hs)]
    funext q
    change T.colors i (((gT h)⁻¹ * aT h) q) = T.colors i ((bt h)⁻¹ q)
    rw [chart_factor h,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [← mid]
  exact reference h (D := D) (by rw [child]; exact tri) (by rw [child]; exact agree)

theorem Ready.returns (r : Ready w d h)
    (hs : (T.back (bt h) i).1.val ∈ T.safeOut w d) :
    aT h * i.1.val ∈ T.core := by
  have s := T.shuffle_position r.base hs
  rw [T.shuffle_back] at s
  rw [s,← mul_assoc,← chart_factor h]
  exact Table.safeOut_stays r.total hs

theorem Ready.plane_color (r : Ready w d h)
    (hs : (T.back (bt h) i).1.val ∈ T.safeOut w d)
    {B B' : Finset (RatFunc k)} (old : Cert B (T.colors i))
    {u : Posn k} {e : ℕ} (hu : small w e u)
    (inc : ∀ p ∈ B, u p ∈ B')
    (agree : ∀ j, T.colors i ((aT h)⁻¹ (u (chooseRep B (T.colors i) j))) =
      T.colors i (chooseRep B (T.colors i) j)) :
    Cert B' (T.colors (T.shuffle (aT h) i)) := by
  rw [forward_colors (r.returns hs)]
  exact old.moves hu inc agree

#print axioms ready
#print axioms Ready.child
#print axioms Ready.middle_cert
#print axioms Ready.base_color
#print axioms Ready.plane_color
end ConcreteF.Physical

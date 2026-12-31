import ThirdGeometry
import Plateau

/-!
# Moving side data between an arbitrary bounded chart and its image plane

The two-center calculation takes place on the actual table. A normalization
of a triangle is a change of the named labels alone. In particular this
step has no boundary loss.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF
variable {k : Type*} [Field k] {w : k} {m : Posn k} {u : ℕ}
  {B : Finset (RatFunc k)} {χ : RatFunc k → Fin 4} {x y z : RatFunc k}

namespace Motions

theorem small.line (hm : small w u m) (x y : RatFunc k) (a : k) :
    m (x + RatFunc.C a * (y-x)) = m x + RatFunc.C a * (m y - m x) := by
  obtain ⟨c,b,r,t,_,_,_,_,q⟩ := hm
  simp only [q,map_add,map_mul,sub_const,map_sub]
  ring

theorem small.line_iff (hm : small w u m) :
    runs (m x) (m y-m x) (m z) ↔ runs x (y-x) z := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,m.injective (h.trans (hm.line _ _ a).symm)⟩
  rintro ⟨a,rfl⟩
  exact ⟨a, hm.line _ _ _⟩

theorem sub_preserves {a : kˣ} {b : k} (q : isSection x) : isSection (sub a b x) := by
  obtain ⟨c,d,rfl⟩ := q
  refine ⟨c*a,c*b+d,?_⟩
  simp only [lin,map_add,map_mul,sub_const,sub_var]
  ring

theorem small.plane (hm : small w u m) :
    ∃ o g, o ∈ opSet w u ∧ g ∈ opSet w u ∧ g ≠ 0 ∧
      ∀ q : RatFunc k, m q ∈ sectionPlane o g ↔ isSection q := by
  obtain ⟨a,b,r,t,_,_,hr,ht,f⟩ := hm
  refine ⟨t,r,ht,hr,r.ne_zero,fun q => ?_⟩
  constructor
  · rintro ⟨l,hl,e⟩
    have he := mul_left_cancel₀ r.ne_zero (add_left_cancel ((f q).symm.trans e))
    rw [←he] at hl
    rw [←sub_inverse a b q]
    exact sub_preserves hl
  exact fun p => ⟨_,sub_preserves p,f q⟩
end Motions

namespace Physical

theorem Exit.push (a : Exit B (χ ∘ m) x y) (hm : small w u m) :
    Exit (B.image m) χ (m x) (m y) := by
  obtain ⟨r,h,c,n⟩ := a
  exact ⟨m r,Finset.mem_image_of_mem _ h,c,mt hm.line_iff.mp n⟩

theorem SideCert.push (a : SideCert B (χ ∘ m) x y z) (hm : small w u m) :
    SideCert (B.image m) χ (m x) (m y) (m z) := by
  obtain ⟨hx,hy,hz,tri,p,q,r⟩ := a
  refine ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hy,
    Finset.mem_image_of_mem _ hz,?_,p.push hm,q.push hm,r.push hm⟩
  have colors := SecondChart.seen_three.mp tri
  exact SecondChart.seen_three.mpr colors

theorem Weak.push (a : Weak B (χ ∘ m)) (hm : small w u m) :
    Weak (B.image m) χ := by
  obtain ⟨x,y,z,q⟩ := a
  exact ⟨_,_,_,q.push hm⟩

theorem Doubles.push (a : Doubles B (χ ∘ m)) : Doubles (B.image m) χ := by
  intro i
  obtain ⟨x,hx,y,hy,ne,c,d⟩ := a i
  exact ⟨m x,Finset.mem_image_of_mem _ hx,m y,Finset.mem_image_of_mem _ hy,
    m.injective.ne ne,c,d⟩

theorem Doubles.mono {C : Finset (RatFunc k)} (a : Doubles B χ) (inc : B ⊆ C) : Doubles C χ := by
  intro i
  obtain ⟨x,hx,y,hy,rest⟩ := a i
  exact ⟨x,inc hx,y,inc hy,rest⟩

theorem frame_direction {o g : RatFunc k} (mx : x ∈ sectionPlane o g)
    (my : y ∈ sectionPlane o g) : y-x ∈ sectionPlane 0 g := by
  obtain ⟨a,ha,rfl⟩ := mx
  obtain ⟨b,hb,rfl⟩ := my
  exact ⟨_,hb.sub ha,by ring⟩

end Physical

namespace Windows
variable {m : Posn Ground} {o g : RatFunc Ground} {t : ℕ}

theorem plane_linear (u : ℕ) : ∀ r ∈ plane u, isSection r := by
  intro r hr
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
  exact ⟨a.1,a.2,rfl⟩

theorem plane_complete {r : RatFunc Ground} (sec : isSection r) (hr : r ∈ opSet omegaK t) :
    r ∈ plane (t+5) := by
  obtain ⟨a,b,rfl⟩ := sec
  exact Finset.mem_image.mpr ⟨(a,b),(mem_points _).mpr (Row.lin_depth hr),rfl⟩

theorem image_depth (hm : small omegaK u m) :
    (plane u).image m ⊆ opSet omegaK (u+u+6) := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
  exact opSet_mono _ (by omega) (hm.act (plane_depth _ hq))

theorem image_plane (eq : ∀ r, m r ∈ sectionPlane o g ↔ isSection r) :
    ∀ r ∈ (plane u).image m, r ∈ sectionPlane o g := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
  exact (eq q).mpr (plane_linear _ q hq)

theorem inverse_depth (hm : small omegaK u m)
    (eq : ∀ r, m r ∈ sectionPlane o g ↔ isSection r) :
    ∀ r ∈ Row.allInFrame omegaK t o g, m⁻¹ r ∈ plane (u+u+t+17) := by
  intro r hr
  obtain ⟨mem,frame⟩ := Finset.mem_filter.mp hr
  have sec := (eq (m⁻¹ r)).mp (by change m (m.symm r) ∈ _; rwa [Equiv.apply_symm_apply])
  exact plane_complete sec (hm.inv_act mem)

end Windows
#print axioms Motions.small.plane
#print axioms Physical.Weak.push
#print axioms Physical.Doubles.push
#print axioms Windows.inverse_depth
end ConcreteF

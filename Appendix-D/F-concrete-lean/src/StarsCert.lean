import MarksBudgetDepth
import StarsGlobal
import FolnerBridgeCert

/-!
# Uniform affine coordinates for an arbitrary row direction

Use the difference under the base shift t ↦ t+1 to read the slope of a
linear section. The affine coordinates of every point on the list then
have depth at most b+10. The direction of the complementary axis is
chosen once, independently of the proposed certificate or coloring.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Row

variable {k : Type*} [Field k] {w : k} {x b : ℕ}
  {o v h g : RatFunc k} {B : Finset (RatFunc k)}

structure Coordinates (w : k) (x : ℕ) (o v h g : RatFunc k) (B : Finset (RatFunc k)) : Prop where
  nonzero : g ≠ 0
  first : v ∈ sectionPlane 0 g
  second : h ∈ sectionPlane 0 g
  independent : ∀ c : k, v ≠ RatFunc.C c * h
  o_small : o ∈ opSet w x
  v_small : v ∈ opSet w x
  h_small : h ∈ opSet w x
  repr : ∀ z ∈ B, ∃ i t : k, RatFunc.C i ∈ opSet w x ∧ RatFunc.C t ∈ opSet w x ∧
    basePoint o v h i t = z

theorem read_slope (a c : k) :
    sub (1:kˣ) 1 (lin a c) - lin a c = RatFunc.C a := by
  simp only [lin,map_add,map_mul,sub_const,sub_var,Units.val_one,map_one]
  ring

theorem lin_depth {a c : k} (m : lin a c ∈ opSet w b) :
    RatFunc.C a ∈ opSet w (b+5) ∧ RatFunc.C c ∈ opSet w (b+5) := by
  have one : RatFunc.C (1:k) ∈ opSet w 0 := by rw [map_one]; exact opSet_one _ _
  have t := sub_mem (a := (1:kˣ)) (b := (1:k)) one one m
  rw [zero_add] at t
  have l : RatFunc.C a ∈ opSet w (b+3) := by
    rw [← read_slope a c]
    exact opSet_sub t (opSet_mono _ (by omega) m)
  refine ⟨opSet_mono _ (by omega) l,?_⟩
  rw [show RatFunc.C c = lin a c - RatFunc.C a * RatFunc.X by simp [lin]]
  exact opSet_sub (opSet_mono _ (by omega) m) (opSet_mul l (opSet_X _ _))

theorem frame_depth (ng : g ≠ 0) (go : g ∈ opSet w b) (oo : o ∈ opSet w b)
    {a c : k} (m : o + g * lin a c ∈ opSet w b) :
    RatFunc.C a ∈ opSet w (b+7) ∧ RatFunc.C c ∈ opSet w (b+7) := by
  have h : lin a c ∈ opSet w (b+2) := by
    rw [show lin a c = (o+g*lin a c - o)/g by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ ng]]
    exact opSet_div (opSet_sub m oo) (opSet_mono _ (Nat.le_succ _) go)
  exact lin_depth h

theorem transverse_constant (ng : g ≠ 0) {a c : k} (nz : a ≠ 0) :
    ∀ t : k, g ≠ RatFunc.C t * (0 + g * lin a c) := by
  intro t eq
  have h : 1 = RatFunc.C t * lin a c := by
    apply mul_left_cancel₀ ng
    rw [mul_one]
    simpa only [zero_add,mul_left_comm g] using eq
  have e := congrArg (sub (1:kˣ) (1:k)) h
  rw [map_one,map_mul,sub_const,h] at e
  have ne : RatFunc.C t ≠ 0 := by
    intro z
    rw [z,zero_mul] at h
    exact one_ne_zero h
  have z := mul_left_cancel₀ ne e
  have zero := read_slope a c
  rw [←z,sub_self] at zero
  exact (map_ne_zero _).mpr nz zero.symm

theorem transverse_variable (ng : g ≠ 0) (c : k) :
    ∀ t : k, g*RatFunc.X ≠ RatFunc.C t * (0 + g * lin 0 c) := by
  intro t eq
  have h : RatFunc.X = RatFunc.C (t*c) := by
    apply mul_left_cancel₀ ng
    rw [map_mul]
    simpa only [lin,map_zero,zero_mul,zero_add,mul_left_comm g] using eq
  have e := congrArg (sub (1:kˣ) (1:k)) h
  rw [sub_const,sub_var,Units.val_one,map_one,one_mul,h] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

theorem uniform_coordinates (ng : g ≠ 0) (nh : h ≠ 0) (hf : h ∈ sectionPlane 0 g)
    (go : g ∈ opSet w b) (oo : o ∈ opSet w b) (ho : h ∈ opSet w b)
    (small : B ⊆ opSet w b) (frame : ∀ y ∈ B, y ∈ sectionPlane o g)
    (hx : b+10 ≤ x) : ∃ v, Coordinates w x o v h g B := by
  obtain ⟨u,hu,eh⟩ := hf
  obtain ⟨a,c,rfl⟩ := hu
  subst h
  have sh := frame_depth ng go (opSet_zero _ _) ho
  have s : 0 + g * lin a c ∈ opSet w x := opSet_mono _ (by omega) ho
  have fo : 0 + g * lin a c ∈ sectionPlane 0 g := ⟨_,⟨a,c,rfl⟩,rfl⟩
  by_cases ha : a = 0
  · subst a
    have nc : RatFunc.C c ≠ 0 := by
      intro h
      simp [lin,h] at nh
    refine ⟨g * RatFunc.X, ng, ⟨RatFunc.X,⟨1,0,by simp [lin]⟩,by simp⟩,
      fo,transverse_variable ng c,opSet_mono _ (by omega) oo,
      opSet_mono _ (by omega) (opSet_mul go (opSet_X _ _)),s,?_⟩
    intro z hz
    obtain ⟨z',hz',ez⟩ := frame _ hz
    obtain ⟨p,q,rfl⟩ := hz'
    have t := frame_depth ng go oo (show o+g*lin p q ∈ opSet w b from ez ▸ small hz)
    refine ⟨p,q/c,opSet_mono _ (by omega) t.1,?_,?_⟩
    · rw [map_div₀]
      exact opSet_mono _ (by omega) (opSet_div t.2 sh.2)
    rw [ez]
    simp only [basePoint,lin,map_zero,zero_mul,zero_add,map_div₀]
    field_simp
    ring
  have nz : RatFunc.C a ≠ 0 := (map_ne_zero _).mpr ha
  refine ⟨g,ng,⟨1,⟨0,1,by simp [lin]⟩,by simp⟩,fo,
    transverse_constant ng ha,opSet_mono _ (by omega) oo,
    opSet_mono _ (by omega) go,s,?_⟩
  intro z hz
  obtain ⟨z',hz',ez⟩ := frame _ hz
  obtain ⟨p,q,rfl⟩ := hz'
  have t := frame_depth ng go oo (show o+g*lin p q ∈ opSet w b from ez ▸ small hz)
  have sl : RatFunc.C (p/a) ∈ opSet w (b+8) := by
    rw [map_div₀]
    exact opSet_div t.1 sh.1
  refine ⟨q-(p/a)*c,p/a,?_,opSet_mono _ (by omega) sl,?_⟩
  · rw [map_sub,map_mul]
    exact opSet_mono _ hx (opSet_sub (opSet_mono _ (by omega) t.2)
      (opSet_mul sl (opSet_mono _ (by omega) sh.2)))
  rw [ez]
  simp only [basePoint,lin,map_sub,map_mul,map_div₀,zero_add]
  field_simp
  ring

#print axioms uniform_coordinates
end ConcreteF.Row

end

/-!
# Translation exclusion for an individual regular certificate

The nine representatives in a Physical.Witness include two points on
different rows in every color. Choose just two such names per color so
the event uses six fixed labels. The selection uses only the positions
of the given representatives.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Row
variable {k : Type*} [Field k] {w : k} {x b d : ℕ}
  {o v h g : RatFunc k} {B : Finset (RatFunc k)} {R : Physical.Rep k}

abbrev Six := Fin 3 × Bool

theorem six_witnessed (W : Six → Witness k k)
    (colors : ∀ i, (W i).c = i.1.succ)
    (apart : ∀ i, (W (i,false)).r ≠ (W (i,true)).r) : Witnessed W := by
  have choose (c : Fin 4) (i j : Fin 3) (tri : names c i.succ j.succ) : covers W c := by
    have off : ∃ s, (W (i,false)).r ≠ (W (j,s)).r := by
      by_cases e : (W (i,false)).r = (W (j,false)).r
      · exact ⟨true,e.trans_ne (apart j)⟩
      exact ⟨false,e⟩
    obtain ⟨s,hs⟩ := off
    refine ⟨(i,false),(j,s),hs,?_⟩
    rw [colors,colors]
    exact tri
  exact ⟨choose 1 1 2 (by unfold names; decide), choose 2 0 2 (by unfold names; decide),
    .inl (choose 3 0 1 (by unfold names; decide))⟩

theorem off_row (R : Physical.Rep k) (ok : ∀ c, H (Finset.univ.image (fun j => R (c,j))) = 1)
    (o v h : RatFunc k) (a t : Fin 3 × Fin 3 → k)
    (rep : ∀ i, basePoint o v h (a i) (t i) = R i) (i : Fin 3) :
    ∃ j, a (i,0) ≠ a (i,j) := by
  by_contra! no
  let X := Finset.univ.image (fun j => R (i,j))
  have zero : height X = 0 := by
    apply vanishing (o := o + RatFunc.C (a (i,0)) * v) (u := h)
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨t (i,j), by rw [no j]; exact (rep _).symm⟩
  have e : H X = 1 := ok i
  simp [H,zero] at e

theorem Coordinates.select (coords : Coordinates w x o v h g B)
    {c : RatFunc k → Fin 4} (hc : Physical.Witness B c R) :
    ∃ W : Six → Witness k k, Marks w x o v h g W ∧
      ∀ (χ : RatFunc k → Fin 4), Physical.Witness B χ R →
        ∀ j, χ (basePoint o v h (W j).r (W j).t) = (W j).c := by
  choose a t ar tr rep using fun i => coords.repr _ (hc.mem i)
  choose j ne using off_row R hc.height o v h a t rep
  let pick := fun i : Six => (i.1,if i.2 then j i.1 else 0)
  let W := fun i : Six => Witness.mk (Spot.mk (a (pick i)) (t (pick i))) i.1.succ
  have ww : Witnessed W := six_witnessed W (fun _ => rfl) (fun i => ne i)
  refine ⟨W, ⟨coords.nonzero,coords.first,coords.second,coords.independent,
    coords.o_small,coords.v_small,coords.h_small,fun i => ar (pick i),fun i => tr (pick i),
    by decide, ww⟩,?_⟩
  intro χ hχ i
  change χ (basePoint o v h (a (pick i)) (t (pick i))) = i.1.succ
  rw [rep]
  exact hχ.color _

def identityPaint : Paint := ⟨Equiv.refl _,rfl⟩

variable [CharZero k] (T : Table k) {α : ℝ}

omit [CharZero k] in
theorem empty_exclusion (C : Finset (Posn k)) {e : ℝ} (ha : 0 < α) (E : T.Active → Prop)
    (empty : ∀ b, ¬E b) :
    TranslationExclusion T E C α e := by
  intro f _ _ _ _ _
  simpa [Table.energyOn,empty] using ha

theorem witness_in_frame (ha : α ∈ Set.Ioc (0:ℝ) 1)
    (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))
    (coords : Coordinates w x o v h g B)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Witness B (T.colors i) R) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) := by
  by_cases ne : ∃ i, E₀ i
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨W,marks,seen⟩ := coords.select (sub i hi)
    exact translation_exclusion T ha hx inv marks test size hd identityPaint E₀
      (fun b hb => seen (T.colors b) (sub b hb))
  exact empty_exclusion T _ ha.1 _ (not_exists.mp ne)

/-- A common list of translations, for any fixed witness and any
subevent of its occurrence on the active rows. -/
theorem witness_exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1)
    (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ)) (hxb : b+10 ≤ x)
    (ng : g ≠ 0) (nh : h ≠ 0) (hf : h ∈ sectionPlane 0 g)
    (go : g ∈ opSet w b) (oo : o ∈ opSet w b) (ho : h ∈ opSet w b)
    (small : B ⊆ opSet w b) (frame : ∀ y ∈ B, y ∈ sectionPlane o g)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Witness B (T.colors i) R) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) := by
  obtain ⟨_,coords⟩ := uniform_coordinates ng nh hf go oo ho small frame hxb
  exact witness_in_frame T ha hx inv coords test size hd _ sub

#print axioms six_witnessed
#print axioms Coordinates.select
#print axioms witness_exclusion
end ConcreteF.Row
end


/-!
# A single finite exclusion test for any regular certificate on a list

The averaging and cutoff estimates are uniform over the nine chosen
labels. Use the sum over at most card(B)^9 representatives for the
union, keeping one fixed list of translations and one tolerance.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P)
noncomputable section
namespace ConcreteF.Row

variable {k : Type*} [Field k] {w : k} {x b d : ℕ}
    {o v h g : RatFunc k} {B : Finset (RatFunc k)} {α : ℝ}
    (T : Table k)

theorem energy_cover {J : Type*} [Fintype J] (E : T.Active → Prop)
    (F : J → T.Active → Prop) (cover : ∀ i, E i → ∃ j, F j i) (f : T.Point → ℝ) :
    T.energyOn E f ≤ ∑ j, T.energyOn (F j) f := by
  unfold Table.energyOn
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have nn (j : J) (_ : j ∈ Finset.univ) :
      0 ≤ T.wt i * flag (F j i) * f (row T T.core i)^2 :=
    mul_nonneg (mul_nonneg (T.wt_nn _) (flag_nn _)) (sq_nonneg _)
  by_cases hi : E i
  · obtain ⟨j,hj⟩ := cover i hi
    refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ j))
    rw [flag_true hi,flag_true hj]
  rw [flag_false hi,mul_zero,zero_mul]
  exact Finset.sum_nonneg nn

theorem exclusion_union {J : Type*} [Fintype J]
    {C : Finset (Posn k)} {β η : ℝ} {E : T.Active → Prop} {F : J → T.Active → Prop}
    (cost : Fintype.card J * β < α)
    (cover : ∀ i, E i → ∃ j, F j i)
    (bound : ∀ j, TranslationExclusion T (F j) C β η) :
    TranslationExclusion T E C α η := by
  intro f hf hp hu hn drift
  refine (energy_cover T E F cover f).trans_lt (lt_of_le_of_lt ?_ cost)
  refine (Finset.sum_le_sum (g := fun _ => β)
    (fun j _ => (bound j f hf hp hu hn drift).le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

abbrev Codes (B : Finset (RatFunc k)) := (Fin 3 × Fin 3) → ↥B

theorem codes_card (B : Finset (RatFunc k)) : Fintype.card (Codes B) = B.card^9 := by
  change Fintype.card ((Fin 3 × Fin 3) → ↥B) = B.card ^ 9
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    show (3:ℕ)*3 = 9 from rfl]

theorem split_budget {n : ℕ} (ha : α ∈ Set.Ioc (0:ℝ) 1)
    (inv : ((n:ℝ)+1) / α ≤ (x:ℝ)) :
    ∃ β : ℝ, β ∈ Set.Ioc (0:ℝ) 1 ∧ β⁻¹ ≤ (x:ℝ) ∧ (n:ℝ)*β < α := by
  have hp : 0 < α := ha.1
  let β := α / ((n:ℝ)+1)
  have hb : 0 < β := by unfold β; positivity
  have full : ((n:ℝ)+1)*β = α := mul_div_cancel₀ _ (by positivity)
  have hle : β ≤ 1 := (div_le_one (by positivity)).mpr
    (ha.2.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  exact ⟨β, ⟨hb,hle⟩,by simpa only [β,inv_div] using inv,
    (mul_lt_mul_of_pos_right (lt_add_one _) hb).trans_eq full⟩

variable [CharZero k]

theorem cert_in_frame (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : ((B.card:ℝ)^9+1)/α ≤ (x:ℝ))
    (coords : Coordinates w x o v h g B)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Cert B (T.colors i)) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) := by
  let rep : Codes B → Physical.Rep k := fun c => Subtype.val ∘ c
  let F := fun c i => Physical.Witness B (T.colors i) (rep c)
  have hI : ((Fintype.card (Codes B):ℝ)+1)/α ≤ (x:ℝ) := by
    rw [codes_card,Nat.cast_pow]
    exact inv
  obtain ⟨β,hβ,invβ,charge⟩ := split_budget ha hI
  refine exclusion_union T (F:=F) charge ?_ ?_
  · intro i hi
    obtain ⟨R,r⟩ := sub i hi
    exact ⟨fun j => ⟨R j,r.mem j⟩,r⟩
  exact fun c => witness_in_frame T hβ hx invβ coords test size hd _ (fun _ hi => hi)

/-- Note H for the full event of regular certificates on B, including
all choices of a certificate and allowing any smaller event. -/
theorem cert_exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : ((B.card:ℝ)^9+1)/α ≤ (x:ℝ)) (hxb : b+10 ≤ x)
    (ng : g ≠ 0) (nh : h ≠ 0) (hf : h ∈ sectionPlane 0 g)
    (go : g ∈ opSet w b) (oo : o ∈ opSet w b) (ho : h ∈ opSet w b)
    (small : B ⊆ opSet w b) (frame : ∀ y ∈ B, y ∈ sectionPlane o g)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Cert B (T.colors i)) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) := by
  obtain ⟨_,coords⟩ := uniform_coordinates ng nh hf go oo ho small frame hxb
  exact cert_in_frame T ha hx inv coords test size hd _ sub

/-- The original plane k+kt with an arbitrary nonzero linear direction. -/
theorem linear_cert_exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : ((B.card:ℝ)^9+1)/α ≤ (x:ℝ)) (hxb : b+10 ≤ x)
    (nh : h ≠ 0) (hf : isSection h) (ho : h ∈ opSet w b)
    (small : B ⊆ opSet w b) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Cert B (T.colors i)) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) :=
  cert_exclusion T ha hx inv hxb one_ne_zero nh ⟨h,hf,by simp⟩
    (opSet_one _ _) (opSet_zero _ _) ho small (fun t ht => ⟨t,linear t ht,by simp⟩)
    test size hd E₀ sub

#print axioms exclusion_union
#print axioms cert_exclusion
#print axioms linear_cert_exclusion
end ConcreteF.Row
end


/-!
# A translation test uniform over all bounded linear lists

The point set is allowed to vary with the coloring. We may take an
arbitrary bounded finite frame list and all of its subsets at once.
Each occurrence of a certificate is captured by the list of all
labels at the indicated depth in the frame. The number of this
larger list's possible representatives is included in the estimate.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E repeatFn)
noncomputable section
namespace ConcreteF.Row

variable {k : Type*} [Field k] {w : k} {x d : ℕ} {α : ℝ}
    {o h g : RatFunc k} {B : Finset (RatFunc k)}

def wide (x : ℕ) := P (P x)
def maxCost (x : ℕ) := E (E (E x))
def tests (w : k) (x : ℕ) (h : RatFunc k) := requests w (wide x) h
def precisionAt (x : ℕ) := rate (wide x)

theorem wide_bound (hx : 100 ≤ x) : x+10 ≤ wide x :=
  (show x+10 ≤ P x by have := room hx; omega).trans (P.grows _)

private theorem five_steps (D : ExplicitCurve.Size) (x n : ℕ) (h : 5 ≤ n) :
    D (D (D (D (D x)))) ≤ repeatFn D.eval n x :=
  ExplicitCurve.repeat_size D D (ExplicitCurve.srefl D) h (le_refl x)

theorem seed_wide (hx : 100 ≤ x) : seed (wide x) ≤ E x := by
  have h : 5 ≤ x^x := (by omega : 5 ≤ x).trans (Nat.le_self_pow (by omega) _)
  exact five_steps P x (x^x) h

theorem need_wide (hx : 100 ≤ x) : need (wide x) ≤ maxCost x :=
  (P.mono (E.mono (seed_wide hx))).trans (Budget.ground_le_E _)

theorem cardinal_simple (w : k) (hx : 100 ≤ x) : (opSet w x).card ≤ P x := by
  have h1 := Nat.mul_le_mul_right x hx
  rw [← sq] at h1
  have he := (show 2+2*x ≤ x^2 by omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 20))
  exact (opSet_card w x).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (he.trans Nat.lt_two_pow_self.le)))

theorem scalar_cost (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : α⁻¹ ≤ (x:ℝ)) (small : B ⊆ opSet w x) :
    ((B.card:ℝ)^9+1)/α ≤ (wide x:ℝ) := by
  have card := (Finset.card_le_card small).trans (cardinal_simple w hx)
  have pow := Sc.pow_le_P (hx.trans (P.grows x)) (by decide : 11 ≤ 125)
  have lo : (2:ℝ) ≤ P x := by exact_mod_cast (by omega : 2 ≤ x).trans (P.grows x)
  have den : (1:ℝ) ≤ P x := by linarith only [lo]
  have up : (B.card:ℝ) ≤ P x := by exact_mod_cast card
  have hi : α⁻¹ ≤ (P x:ℝ) := inv.trans (Nat.cast_le.mpr (P.grows _))
  have pos := ha.1
  have h1 := one_le_pow₀ den (n:=9)
  rw [div_eq_mul_inv]
  calc
    _ ≤ ((P x:ℝ)^9+1)*P x := by gcongr
    _ ≤ (2*(P x:ℝ)^9)*P x :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) (Nat.cast_nonneg _)
    _ ≤ ((P x:ℝ)*(P x:ℝ)^9)*P x := by gcongr
    _ = (P x:ℝ)^11 := by ring
    _ ≤ (wide x:ℝ) := by exact_mod_cast pow

theorem test_small (hx : 100 ≤ x) (hh : h ∈ opSet w x)
    {q : Posn k} (hq : q ∈ tests w x h) : Motions.small w (maxCost x) q := by
  have sx : x ≤ wide x := (Nat.le_add_right _ _).trans (wide_bound hx)
  exact (requests_depth (opSet_mono _ sx hh) hq).mono
    ((depth_room _).trans (need_wide hx))

private theorem card_shifts (w : k) (y : ℕ) (h : RatFunc k) (lo : 100 ≤ y) :
    ((scalars w y).image (motion h)).card ≤ P y := by
  have le : (scalars w y).card ≤ (opSet w y).card :=
    Finset.card_le_card_of_injOn RatFunc.C (fun _ g => scalar_iff.mp g)
      RatFunc.C_injective.injOn
  exact Finset.card_image_le.trans (le.trans (cardinal_simple w lo))

theorem test_card (w : k) (hx : 100 ≤ x) (h : RatFunc k) :
    (tests w x h).card ≤ maxCost x := by
  have a : 100 ≤ wide x := hx.trans ((Nat.le_add_right _ _).trans (wide_bound hx))
  have lo : 100 ≤ cap (wide x) := (a.trans (seed_lower _)).trans (seed_le_cap _)
  exact (card_shifts w _ h lo).trans (need_wide hx)

theorem precision_lower (hx : 100 ≤ x) :
    (maxCost x:ℝ)⁻¹ ≤ precisionAt x := by
  have hw : 100 ≤ wide x := hx.trans ((Nat.le_add_right _ _).trans (wide_bound hx))
  have hp := hw.trans (seed_lower _)
  have lo : 2*seed (wide x) ≤ reach (wide x) :=
    Nat.le_mul_of_pos_right _ (by unfold stepDepth; omega)
  have hi : reach (wide x) ≤ maxCost x :=
    (show reach (wide x) ≤ need (wide x) by have := reach_bound hw; omega).trans (need_wide hx)
  exact (inv_le_inv₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).mpr
    (Nat.cast_le.mpr (lo.trans hi))

def allInFrame (w : k) (x : ℕ) (o g : RatFunc k) :=
  (opSet w x).filter (fun y => y ∈ sectionPlane o g)

def anyCert (T : Table k) (w : k) (x : ℕ) (o g : RatFunc k) (i : T.Active) :=
  ∃ B, B ⊆ opSet w x ∧ (∀ y ∈ B, y ∈ sectionPlane o g) ∧ Physical.Cert B (T.colors i)

theorem anyCert_iff (T : Table k) (i : T.Active) :
    anyCert T w x o g i ↔ Physical.Cert (allInFrame w x o g) (T.colors i) := by
  constructor
  · rintro ⟨B,small,frame,h⟩
    exact h.mono fun y hy => Finset.mem_filter.mpr ⟨small hy,frame y hy⟩
  intro h
  exact ⟨_,Finset.filter_subset _ _,fun _ hy => (Finset.mem_filter.mp hy).2,h⟩

variable [CharZero k] (T : Table k)

theorem uniform_exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : α⁻¹ ≤ (x:ℝ))
    (ng : g ≠ 0) (nh : h ≠ 0) (hf : h ∈ sectionPlane 0 g)
    (go : g ∈ opSet w x) (oo : o ∈ opSet w x) (ho : h ∈ opSet w x)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : maxCost x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → anyCert T w x o g i) :
    TranslationExclusion T E₀ (tests w x h) α (precisionAt x) := by
  have le := wide_bound hx
  have e : 100 ≤ wide x := by omega
  have inc : allInFrame w x o g ⊆ opSet w x := Finset.filter_subset _ _
  exact cert_exclusion T ha e (scalar_cost ha hx inv inc) le ng nh hf go oo ho inc
    (fun _ hy => (Finset.mem_filter.mp hy).2) test size ((need_wide hx).trans hd) _
    (fun i eh => (anyCert_iff T i).mp (sub i eh))

theorem regular_linear (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : α⁻¹ ≤ (x:ℝ))
    (nh : h ≠ 0) (hf : isSection h) (ho : h ∈ opSet w x)
    (small : B ⊆ opSet w x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : maxCost x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Cert B (T.colors i)) :
    TranslationExclusion T E₀ (tests w x h) α (precisionAt x) :=
  uniform_exclusion T ha hx inv one_ne_zero nh ⟨h,hf,by simp⟩
    (opSet_one _ _) (opSet_zero _ _) ho test size hd E₀
    (fun i hi => ⟨B,small,fun y hy => ⟨y,linear y hy,by simp⟩,sub i hi⟩)


/-- Constant translations in the original coefficient plane, in the form
used by the signed single-place test. -/
theorem regular_constant (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : α⁻¹ ≤ (x:ℝ))
    (small : B ⊆ opSet w x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : maxCost x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Cert B (T.colors i)) :
    TranslationExclusion T E₀
      ((scalars w (cap (wide x))).image (fun t => Motions.translation (RatFunc.C t)))
      α (precisionAt x) := by
  have one : isSection (1 : RatFunc k) := ⟨0,1,by simp [lin]⟩
  have eq : motion (1 : RatFunc k) = (fun t => Motions.translation (RatFunc.C t)) :=
    funext (fun t => by rw [motion,mul_one])
  rw [←eq]
  exact regular_linear T ha hx inv one_ne_zero one (opSet_one _ _) small linear test size hd E₀ sub

#print axioms regular_constant

#print axioms precision_lower
#print axioms test_card
#print axioms test_small
#print axioms uniform_exclusion
#print axioms regular_linear
end ConcreteF.Row

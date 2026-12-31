import ResidualSides

/-!
# Transport of finite good-side witnesses

The change of coordinates g sends normalized sections to the original
sections. On the table replace the core by its left translate by g⁻¹,
leaving the source and the weights unchanged. Transporting back gives
the conjugated motion on the original table, with explicit depth loss.
-/
open scoped Classical NumberField
open RationalSections ExplicitCurve RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
noncomputable section
namespace ConcreteF.Pencil
set_option maxRecDepth 4500
set_option maxHeartbeats 900000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {k : Type*} [Field k] (T : Table k) (g : Posn k)
    {w : k} {d u n : ℕ}

abbrev frame : Table k :=
  { T with core := T.core.image (fun h => g⁻¹*h)
           nonempty := T.nonempty.image _ }

theorem frame_card : (frame T g).core.card = T.core.card :=
  Finset.card_image_of_injective _ (Equiv.mulLeft g⁻¹).injective

def frameRow (i : T.Active) : (frame T g).Active :=
  (⟨g⁻¹*i.1.val, Finset.mem_image.mpr ⟨_,i.1.property,rfl⟩⟩, i.2)

def frameEquiv : T.Active ≃ (frame T g).Active :=
  Equiv.ofBijective (frameRow T g) (by
    constructor
    · intro i j eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val a))) b
    · rintro ⟨⟨h,hh⟩,j⟩
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hh
      exact ⟨(⟨l,hl⟩,j),rfl⟩)

theorem frame_wt (i : T.Active) :
    (frame T g).wt (frameRow T g i) = T.wt i := by
  unfold Table.wt Table.vol
  rw [frame_card]
  rfl

theorem frame_read (h : Posn k) (j : Fin T.n) (x : RatFunc k) :
    (frame T g).read (h,j) x = T.read (g*h,j) (g x) := by
  rw [show T.read (g*h,j) (g x) = _ from T.read_act g (h,j) (g x)]
  rw [show g⁻¹ (g x) = x from g.symm_apply_apply x]
  rfl

theorem frame_colors (i : T.Active) (x : RatFunc k) :
    (frame T g).colors (frameRow T g i) x = T.colors i (g x) :=
  T.read_pull g (i.1.val,i.2) x

theorem frame_mass (P : (frame T g).Active → Prop) :
    mass T.wt (fun i => P (frameRow T g i)) = mass (frame T g).wt P := by
  unfold mass
  rw [← (frameEquiv T g).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← frame_wt T g i]
  rfl

variable {T g}
theorem frame_inc (hg : small w u g) (lim : n+3*u+16 ≤ d)
    {h : Posn k} (hh : h ∈ (frame T g).expand w n) :
    g*h ∈ T.expand w d := by
  obtain ⟨m,hm,p,hp,rfl⟩ := Finset.mem_image₂.mp hh
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_image₂.mpr ⟨g*m*g⁻¹, mem_pool.mpr
    (((hg.mul (mem_pool.mp hm)).mul hg.inv).mono (by omega)),l,hl,?_⟩
  simp only [mul_assoc]

theorem frame_size (hg : small w u g) (lim : n+3*u+16 ≤ d)
    (size : (T.expand w d).card ≤ 2*T.core.card) :
    ((frame T g).expand w n).card ≤ 2*(frame T g).core.card := by
  rw [frame_card]
  refine le_trans ?_ size
  exact Finset.card_le_card_of_injOn (fun h => g*h)
    (fun _ hh => frame_inc hg lim hh) (Equiv.mulLeft g).injective.injOn

theorem frame_tests (hg : small w u g) (lim : n+3*u+16 ≤ d)
    (test : T.tests w d) : (frame T g).tests w n := by
  intro h hh t ht
  have inc : t.image g ⊆ opSet w d := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact opSet_mono _ (by omega) (hg.act (ht hy))
  rw [← hg.height_image t, ← test _ (frame_inc hg lim hh) _ inc]
  unfold mass
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [show (frame T g).read (h,i) = T.read (g*h,i) ∘ g from funext (frame_read T g h i)]
  simp only [seen_image, Finset.coe_image, Set.image_comp]

theorem frame_norm (T : Table k) (g : Posn k) (f : (frame T g).Point → ℝ) :
    rootNorm T (shift T g f) = rootNorm (frame T g) f := by
  have vol : (frame T g).vol = T.vol := by
    funext i
    unfold Table.vol
    rw [frame_card]
  rw [rootNorm,sqNorm_shift,rootNorm]
  unfold sqNorm
  rw [vol]

theorem frame_drift (T : Table k) (g : Posn k) (f : (frame T g).Point → ℝ)
    {b c : Posn k} (h : g*b = c*g) :
    rootNorm T (shift T c (shift T g f) - shift T g f) =
      rootNorm (frame T g) (shift (frame T g) b f - f) := by
  rw [← shift_mul,← h,shift_mul,← shift_sub]
  exact frame_norm T g _

theorem frame_support (hg : small w u g) (lim : n+3*u+16 ≤ d)
    {f : (frame T g).Point → ℝ}
    (sup : ∀ p : (frame T g).Point, p.1 ∉ (frame T g).expand w n → f p = 0)
    (p : T.Point) (hp : p.1 ∉ T.expand w d) : shift T g f p = 0 := by
  apply sup
  intro h
  have inc := frame_inc hg lim (T := T) (h := g⁻¹*p.1) h
  exact hp (by simpa only [mul_inv_cancel_left] using inc)

variable {U : Table Ground} {a : Posn Ground}
    {I : Type} {K : Size} {A e E : ℕ} {α t : ℝ}
    {W : U.Active → Prop} {W' : (frame U a).Active → Prop}
    {m c M C : I → Ground}

theorem frame_cover (ha : small omegaK u a) (lim : e+3*u+16 ≤ E)
    (event : ∀ i, W i → W' (frameRow U a i))
    (op : ∀ i r, a*rowOp (m i) (c i) r = rowOp (M i) (C i) r*a)
    (cov : Covered (frame U a) K A e W' m c α t) :
    Covered U K A E W M C α t := by
  obtain ⟨l,b,al,lb,be,f,hit,norm⟩ := cov
  refine ⟨l,b,al,lb,by omega,fun i => shift U a (f i),?_,fun i => ?_⟩
  · rw [← frame_mass U a] at hit
    exact lt_of_le_of_lt (mass_mono U.wt_nn
      (fun i hi => ⟨event i hi.1,hi.2⟩)) hit
  obtain ⟨fin,pos,bd,sz,sup,mv⟩ := norm i
  have fin' : FiniteVec U (f i) := fin
  refine ⟨fin'.shift a,shift_nonneg U a pos,fun p => bd _,(frame_norm U a _).trans_le sz,
    frame_support ha (by omega) sup,fun v hv => ?_⟩
  exact (frame_drift U a _ (op i v)).trans_le (mv v hv)

#print axioms frame_tests
#print axioms frame_size
#print axioms frame_cover
end ConcreteF.Pencil

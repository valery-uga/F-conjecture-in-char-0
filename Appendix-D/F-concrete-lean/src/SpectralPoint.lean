import SpectralOutput

/-!
# Pointwise bounds and arithmetic depth for the signed terms

Each single term is one positive average or the difference of two
positive averages. The support calculation counts one shift and one
inverse shift per place in the product, including terms of weight zero.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G A S : Type*} [Field k] [CommGroup G] [Fintype A]
    (T : Table k) (D : G →* Posn k) {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v))
    (x : S → A → G) {f : T.Point → ℝ}

theorem apply_P_unit {p : A → ℝ} (hp : IsLaw p) (X : A → G)
    (f0 : 0 ≤ f) (f1 : ∀ i, f i ≤ 1) :
    0 ≤ applyOp T D (P p X) f ∧ ∀ i, applyOp T D (P p X) f i ≤ 1 := by
  rw [apply_P]
  refine ⟨mix_nn T hp (fun a => shift_nonneg T _ f0),fun i => ?_⟩
  exact hp.le (f := fun a => shift T (D (X a)) f i) (fun a => f1 _)

include hq in
theorem product_unit (V : Finset S) (f0 : 0 ≤ f) (f1 : ∀ i, f i ≤ 1) :
    0 ≤ applyOp T D (∏ v ∈ V, R (q v) (x v)) f ∧
    ∀ i, applyOp T D (∏ v ∈ V, R (q v) (x v)) f i ≤ 1 := by
  induction V using Finset.induction_on with
  | empty => rw [Finset.prod_empty,apply_one]; exact ⟨f0,f1⟩
  | @insert v V hn ih =>
    rw [Finset.prod_insert hn,apply_mul,R,apply_mul]
    obtain ⟨p,b⟩ := apply_P_unit T D (hq v) (x v) ih.1 ih.2
    exact apply_P_unit T D (hq v) _ p b

section Depth
variable {w : k} {n e : ℕ}
def Supported (w : k) (n : ℕ) (f : T.Point → ℝ) : Prop :=
  ∀ i, i.1 ∉ T.expand w n → f i = 0

theorem Supported.mono {T : Table k} {f : T.Point → ℝ} (h : Supported T w n f) {r : ℕ} (nr : n ≤ r) :
    Supported T w r f := by
  intro i hi
  apply h
  intro m
  obtain ⟨a,ha,g,hg,he⟩ := Finset.mem_image₂.mp m
  exact hi (Finset.mem_image₂.mpr ⟨a,pool_mono w nr ha,g,hg,he⟩)

theorem shifted {g : Posn k} (hg : small w e g) (h : Supported T w n f) :
    Supported T w (n+(e+4)) (shift T g f) := by
  intro i hi
  apply h
  intro t
  obtain ⟨a,ha,b,hb,e'⟩ := Finset.mem_image₂.mp t
  apply hi
  have s := (hg.mul (mem_pool.mp ha)).mono (show e+n+4 ≤ n+(e+4) by omega)
  refine Finset.mem_image₂.mpr ⟨g*a,mem_pool.mpr s,b,hb,?_⟩
  change a*b = g⁻¹*i.1 at e'
  rw [mul_assoc,e',mul_inv_cancel_left]

theorem average_supported {p : A → ℝ} {X : A → G}
    (hg : ∀ a, small w e (D (X a))) (h : Supported T w n f) :
    Supported T w (n+(e+4)) (applyOp T D (P p X) f) := by
  rw [apply_P]
  exact mix_support T _ _ _ (fun a => shifted T (hg a) h)

theorem product_supported (q : S → A → ℝ) (V : Finset S)
    (hg : ∀ v a, small w e (D (x v a))) (h : Supported T w n f) :
    Supported T w (n+V.card*(3*e+16)) (applyOp T D (∏ v ∈ V, R (q v) (x v)) f) := by
  induction V using Finset.induction_on with
  | empty => simpa only [Finset.card_empty,zero_mul,add_zero,Finset.prod_empty,apply_one] using h
  | @insert v V hv ih =>
    rw [Finset.prod_insert hv,Finset.card_insert_of_notMem hv,add_mul,one_mul,apply_mul,R,apply_mul]
    have a (j) : small w (e+e+8) (D ((x v j)⁻¹)) := by rw [map_inv]; exact (hg v j).inv
    exact (average_supported T D (p := q v) (X := fun j => (x v j)⁻¹) a
      (average_supported T D (p := q v) (hg v) ih)).mono (by omega)
end Depth

variable [Fintype S]

theorem B_K (q : S → A → ℝ) (v₀ v : S) :
    B q x v₀ v = K q x {v} - if v = v₀ then 0 else K q x ∅ := by
  have eq : R (q v) (x v) * K q x {v} = K q x ∅ := by
    simp only [K,Finset.sdiff_empty,Finset.sdiff_singleton_eq_erase]
    rw [mul_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  rw [B,W,W,Finset.prod_singleton,Finset.prod_empty,one_mul,
    sub_mul,one_mul,eq]
  split <;> simp

include hq in
theorem B_pointwise (v₀ v : S) (f0 : 0 ≤ f) (f1 : ∀ i, f i ≤ 1) (i : T.Point) :
    |applyOp T D (B q x v₀ v) f i| ≤ 1 := by
  have b (L : Finset S) : 0 ≤ applyOp T D (K q x L) f i ∧
      applyOp T D (K q x L) f i ≤ 1 := by
    obtain ⟨a,c⟩ := product_unit T D hq x (Finset.univ \ L) f0 f1
    exact ⟨a i,c i⟩
  rw [B_K]
  split
  · rw [sub_zero,abs_of_nonneg (b _).1]
    exact (b _).2
  rw [map_sub,LinearMap.sub_apply,Pi.sub_apply,abs_le]
  constructor <;> linarith only [(b {v}).1,(b {v}).2,(b ∅).1,(b ∅).2]

theorem B_supported {w : k} {n e : ℕ} (q : S → A → ℝ) (v₀ v : S)
    (hg : ∀ j a, small w e (D (x j a))) (hf : Supported T w n f) :
    Supported T w (n+Fintype.card S*(3*e+16)) (applyOp T D (B q x v₀ v) f) := by
  have h (L : Finset S) : Supported T w (n+Fintype.card S*(3*e+16))
      (applyOp T D (K q x L) f) :=
    (product_supported T D x q (Finset.univ \ L) hg hf).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ _)) _)
  rw [B_K]
  split
  · rw [sub_zero]
    exact h _
  rw [map_sub,LinearMap.sub_apply]
  intro i hi
  rw [Pi.sub_apply,h _ _ hi,h _ _ hi,sub_self]

#print axioms B_pointwise
#print axioms B_supported
end ConcreteF.TriEnergy.Spectral

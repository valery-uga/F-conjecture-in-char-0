import MotionOpsBase
import Growth

/-!
# Bounded arithmetic depth of coordinate changes

A substitution of depth d sends a depth-n expression to one of depth
at most d+n+2. A target translation and scaling cost at most two more
levels. The finite pool codes each motion by four scalar expressions.
-/

open scoped Classical
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var H)
noncomputable section
namespace ConcreteF.Motions

variable {k : Type*} [Field k]
variable {w : k} {d e n : ℕ} {g h : Equiv.Perm (RatFunc k)}
variable {a : kˣ} {b : k} {u : (RatFunc k)ˣ} {v x : RatFunc k}

/-- In a rational expression, replace the base variable by a*t+b. -/
theorem sub_mem (ha : RatFunc.C (a:k) ∈ opSet w d) (hb : RatFunc.C b ∈ opSet w d)
    (hx : x ∈ opSet w n) : sub a b x ∈ opSet w (d+n+2) := by
  induction n generalizing x with
  | zero =>
    simp only [opSet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [map_zero]; exact opSet_zero _ _
    · rw [map_one]; exact opSet_one _ _
    · rw [sub_var]
      exact opSet_add (opSet_mul ha (opSet_X _ _)) (opSet_mono _ (Nat.le_succ _) hb)
    · rw [sub_const]; exact opSet_C _ _
  | succ n ih =>
    rw [show d+n.succ+2 = (d+n+2)+1 by omega]
    rcases mem_opSet_succ.mp hx with hx |
      ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,q,hq,rfl⟩
    · exact opSet_mono _ (Nat.le_succ _) (ih hx)
    · rw [map_add]; exact opSet_add (ih hp) (ih hq)
    · rw [map_sub]; exact opSet_sub (ih hp) (ih hq)
    · rw [map_mul]; exact opSet_mul (ih hp) (ih hq)
    · rw [map_div₀]; exact opSet_div (ih hp) (ih hq)

theorem small.act (hg : small w d g) (hx : x ∈ opSet w n) :
    g x ∈ opSet w (d+n+4) := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,f⟩ := hg
  rw [f]
  exact opSet_add (opSet_mono w (show d ≤ d+n+3 by omega) hv)
    (opSet_mul (opSet_mono w (show d ≤ d+n+2 by omega) hu) (sub_mem ha hb hx))

theorem small.mul (hg : small w d g) (hh : small w e h) : small w (d+e+4) (g*h) := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,rfl⟩ := hg.represent
  obtain ⟨c,f,r,z,hc,hf,hr,hz,rfl⟩ := hh.represent
  rw [motion_mul]
  apply small_motion
  · rw [Units.val_mul,map_mul]
    exact opSet_mono w (show d+e+1 ≤ d+e+4 by omega)
      (opSet_mul (opSet_mono _ (by omega) hc) (opSet_mono _ (by omega) ha))
  · rw [map_add,map_mul]
    exact opSet_mono w (show d+e+2 ≤ d+e+4 by omega)
      (opSet_add (opSet_mul (opSet_mono _ (by omega) hc) (opSet_mono _ (by omega) hb))
        (opSet_mono _ (by omega) hf))
  · rw [Units.val_mul,onUnit_val]
    exact opSet_mono w (show d+e+3 ≤ d+e+4 by omega)
      (opSet_mul (opSet_mono _ (by omega) hu) (sub_mem ha hb hr))
  · exact opSet_add (opSet_mono w (show d ≤ d+e+3 by omega) hv)
      (opSet_mul (opSet_mono _ (by omega) hu) (sub_mem ha hb hz))

theorem small.inv (hg : small w d g) : small w (d+d+8) g⁻¹ := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,rfl⟩ := hg.represent
  let c := a⁻¹
  let f := -((c:k)*b)
  have hc : RatFunc.C (c:k) ∈ opSet w (d+1) := by
    rw [show c = a⁻¹ from rfl, Units.val_inv_eq_inv_val,map_inv₀]
    exact opSet_inv ha
  have hf : RatFunc.C f ∈ opSet w (d+3) := by
    rw [show f = -((c:k)*b) from rfl,map_neg,map_mul]
    exact opSet_neg (opSet_mul hc (opSet_mono _ (Nat.le_succ _) hb))
  have hc' := opSet_mono w (show d+1 ≤ d+3 by omega) hc
  have hs := sub_mem hc' hf hu
  have hv' := sub_mem hc' hf hv
  have hu' : ((onUnit c f u)⁻¹ : (RatFunc k)ˣ).val ∈ opSet w (d+d+6) := by
    rw [Units.val_inv_eq_inv_val,onUnit_val]
    exact opSet_mono w (by omega) (opSet_inv hs)
  rw [motion_inv]
  apply small_motion
  · exact opSet_mono w (by omega) hc
  · exact opSet_mono w (by omega) hf
  · exact opSet_mono w (by omega) hu'
  · exact opSet_neg (opSet_mul hu' (opSet_mono w (by omega) hv'))

theorem small.inv_act (hg : small w d g) (hx : x ∈ opSet w n) :
    g⁻¹ x ∈ opSet w (d+d+n+12) :=
  opSet_mono w (by omega) (hg.inv.act hx)

/-- Every bounded motion preserves all height tests, without requiring
the finite list itself to be invariant. -/
theorem small.height (hg : small w d g) (s : Finset (RatFunc k)) :
    H (s.map g.toEmbedding) = H s := by
  obtain ⟨a,b,u,v,_,_,_,_,f⟩ := hg
  apply RationalSections.LabelHeight.reindex s g (sub a b) u.ne_zero
  · intro x y
    rw [f,f,map_sub]
    ring
  · intro p
    open RationalSections.LabelHeight Polynomial in
      exact ⟨poly a b p,(sub_at a b p).symm,by
        rw [poly_at,natDegree_comp,natDegree_add_C,natDegree_C_mul_X _ a.ne_zero,mul_one]⟩
  · intro p
    obtain ⟨q,rfl⟩ := (RationalSections.LabelHeight.poly a b).surjective p
    exact ⟨q,RationalSections.LabelHeight.sub_at a b q⟩

theorem small.height_image (hg : small w d g) (s : Finset (RatFunc k)) :
    H (s.image g) = H s := by
  have h := hg.height s
  rw [Finset.map_eq_image] at h
  exact h

private abbrev Quad (w : k) (d : ℕ) :=
  ↥(opSet w d) × ↥(opSet w d) × ↥(opSet w d) × ↥(opSet w d)

private theorem code {I : Type*} {f : I → Equiv.Perm (RatFunc k)}
    (inj : Function.Injective f) (hs : ∀ i, small w d (f i)) :
    ∃ c : I → Quad w d, Function.Injective c := by
  choose a b u v ha hb hu hv eq using fun i => (hs i).represent
  refine ⟨fun i => (⟨_,ha i⟩,⟨_,hb i⟩,⟨_,hu i⟩,⟨_,hv i⟩),?_⟩
  intro i j h
  apply inj
  have ca : a i = a j := Units.ext
    (RatFunc.C_injective (congrArg (fun t : Quad w d => t.1.val) h))
  have cb : b i = b j := RatFunc.C_injective
    (congrArg (fun t : Quad w d => t.2.1.val) h)
  have cu : u i = u j := Units.ext (congrArg (fun t : Quad w d => t.2.2.1.val) h)
  have cv : v i = v j := congrArg (fun t : Quad w d => t.2.2.2.val) h
  rw [eq i,eq j,ca,cb,cu,cv]

theorem small_finite (w : k) (d : ℕ) : {g | small w d g}.Finite := by
  obtain ⟨c,hc⟩ := code (f := fun i : {g // small w d g} => i.val)
    Subtype.val_injective (fun i => i.property)
  exact Finite.of_injective c hc

def pool (w : k) (d : ℕ) : Finset (Equiv.Perm (RatFunc k)) :=
  (small_finite w d).toFinset

@[simp] theorem mem_pool : g ∈ pool w d ↔ small w d g :=
  Set.Finite.mem_toFinset _

theorem pool_mono (w : k) (hde : d ≤ e) : pool w d ⊆ pool w e :=
  fun _ hg => mem_pool.mpr ((mem_pool.mp hg).mono hde)

theorem pool_card_raw (w : k) (d : ℕ) : (pool w d).card ≤ (opSet w d).card ^ 4 := by
  obtain ⟨c,hc⟩ := code (f := fun i : ↥(pool w d) => i.val)
    Subtype.val_injective (fun i => mem_pool.mp i.property)
  have h := Fintype.card_le_of_injective c hc
  simp only [Quad,Fintype.card_prod,Fintype.card_coe] at h
  exact h.trans_eq (by ring)

theorem pool_card (w : k) (hd : 100 ≤ d) : (pool w d).card ≤ ExplicitCurve.P d := by
  apply (pool_card_raw w d).trans
  apply (Nat.pow_le_pow_left (opSet_card w d) 4).trans
  have hd₂ : 2 + 2*d + 2 ≤ d^20 := by
    have ht : 4*d ≤ d*d := Nat.mul_le_mul_right d (by omega)
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 2 ≤ 20))
    rw [sq]
    omega
  change (2^(2^(2+2*d)))^(2^2) ≤ 2^(2^(2^(d^20)))
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (hd₂.trans Nat.lt_two_pow_self.le))

#print axioms sub_mem
#print axioms small.act
#print axioms small.mul
#print axioms small.inv
#print axioms small.height
#print axioms pool_card

end ConcreteF.Motions

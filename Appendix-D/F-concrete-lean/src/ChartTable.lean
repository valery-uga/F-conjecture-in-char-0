import ChartColor
import Table

/-!
# Group positions used in the two finite nets

The three motions in the factorization have bounded parameters. The
horizontal triangle on a pulled-back coloring gives a reference event
on the intermediate plane when the single comparison at X succeeds.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.SecondChart

variable {k : Type*} [Field k] {w : k} {n e m : ℕ}
variable {x y z : k × k} (h : Good x y z)
variable {χ : RatFunc k → Fin 4}

def timesX : Posn k :=
  scale (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

@[simp] theorem timesX_apply (u : RatFunc k) : timesX u = RatFunc.X * u := rfl

theorem small_timesX (w : k) (d : ℕ) : small w d timesX :=
  small_scale (opSet_X w d)

theorem factor_perm : gT h = aT h * timesX * (dT h).toEquiv :=
  Equiv.Perm.ext (factor h)

theorem small_gT (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    small w (n+5) (gT h) :=
  ⟨Units.mk0 (tauSlope x y z) h.tauSlope_ne, tauIntercept x y z,
    Units.mk0 (sec z-sec y) (sub_ne_zero.mpr h.sec_ne.2.2), sec y,
    tauSlope_mem hx hy hz,tauIntercept_mem hx hy hz,
    opSet_mono w (show n+3 ≤ n+5 by omega) (side_mem hy hz),
    opSet_mono w (show n+2 ≤ n+5 by omega) hy.sec_mem, gT_apply h⟩

theorem small_aT (hy : Bdd w n y) (hz : Bdd w n z) :
    small w (n+3) (aT h) := by
  refine ⟨1,-shift y z,Units.mk0 (RatFunc.C (ell y z)) ((map_ne_zero _).mpr h.ell_ne),
    sec y,?_,?_,opSet_mono w (show n+1 ≤ n+3 by omega) (ell_mem hy hz),
    opSet_mono w (Nat.le_succ _) hy.sec_mem,aT_apply h⟩
  · rw [Units.val_one,map_one]
    exact opSet_one _ _
  · rw [map_neg]
    exact opSet_neg (shift_mem hy hz)

theorem dT_sub (R : RatFunc k) :
    dT h R = sub (Units.mk0 (tauSlope x y z) h.tauSlope_ne)
      (tauSlope x y z * shift y z + tauIntercept x y z) R := by
  rw [dT_apply,U,V,sub_comp,mul_one]
  rfl

theorem small_dT (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    small w (n+7) (dT h).toEquiv := by
  refine ⟨Units.mk0 (tauSlope x y z) h.tauSlope_ne,
    tauSlope x y z * shift y z + tauIntercept x y z,1,0,
    opSet_mono w (show n+5 ≤ n+7 by omega) (tauSlope_mem hx hy hz),
    ?_,opSet_one _ _,opSet_zero _ _,?_⟩
  · rw [map_add,map_mul]
    exact opSet_add (opSet_mul (tauSlope_mem hx hy hz)
      (opSet_mono _ (by omega) (shift_mem hy hz)))
      (opSet_mono _ (Nat.le_succ _) (tauIntercept_mem hx hy hz))
  · intro R
    rw [zero_add,Units.val_one,one_mul]
    exact dT_sub h R

/-- The reference triple on the intermediate plane. -/
def refSet (D : RatFunc k ≃ₐ[k] RatFunc k) : Finset (RatFunc k) :=
  {0,RatFunc.X,RatFunc.X * D RatFunc.X}

variable {D : RatFunc k ≃ₐ[k] RatFunc k}

theorem ref_eq (D : RatFunc k ≃ₐ[k] RatFunc k) :
    refSet D = ({0,1,RatFunc.X} : Finset (RatFunc k)).map
                   (timesX * D.toEquiv).toEmbedding := by
  simp [refSet]

theorem ref_height (s : small w e D.toEquiv) : H (refSet D) = 1 := by
  rw [ref_eq,((small_timesX w 0).mul s).height,height_anchor]

theorem ref_subset (v : D RatFunc.X ∈ opSet w e) :
    refSet D ⊆ opSet w (e+1) :=
  Finset.insert_subset (opSet_zero _ _) (Finset.insert_subset (opSet_X _ _)
    (Finset.singleton_subset_iff.mpr (opSet_mul (opSet_X _ _) v)))

theorem reference
    (tri : seen {0,1,RatFunc.X} (χ ∘ gT h))
    (agrees : (χ ∘ gT h) ((dT h).symm (D RatFunc.X)) = (χ ∘ gT h) RatFunc.X) :
    seen (refSet D) (χ ∘ aT h) := by
  unfold refSet
  rw [seen_three]
  rw [seen_three] at tri
  simp only [Function.comp_apply,factor h,map_zero,map_one,mul_zero,mul_one,
    AlgEquiv.apply_symm_apply] at agrees tri
  simp only [Function.comp_apply,agrees]
  exact tri

section Arrays
variable {I : Type*} [Fintype I] {wt : I → ℝ}
variable {C : I → RatFunc k → Fin 4} {S T : Finset (RatFunc k)}

theorem ref_mass (s : small w e D.toEquiv)
    (law : ArrayLaw S wt C) (inc : refSet D ⊆ S) :
    mass wt (fun i => seen (refSet D) (C i)) = 1 :=
  (law _ inc).trans (ref_height s)

theorem array_read (g : Posn k) (a : ∀ t, H (Finset.map g.toEmbedding t) = H t)
    (law : ArrayLaw S wt C) (sub : ∀ R ∈ T, g R ∈ S) :
    ArrayLaw T wt (fun i => C i ∘ g) := by
  intro t ht
  have inc : t.map g.toEmbedding ⊆ S := by
    intro R hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hr
    exact sub u (ht hu)
  simp only [read_seen]
  exact (law _ inc).trans (a t)

theorem array_gT (law : ArrayLaw S wt C)
    (sub : opSet w (n+e+9) ⊆ S) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    ArrayLaw (opSet w e) wt (fun i => C i ∘ gT h) :=
  array_read _ (gT_height h) law fun _ r => sub (gT_mem h hx hy hz r)

theorem array_gT_inv (law : ArrayLaw S wt C)
    (sub : opSet w (n+e+11) ⊆ S) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    ArrayLaw (opSet w e) wt (fun i => C i ∘ (gT h).symm) :=
  array_read _ (inv_height h) law fun _ r => sub (gT_inv_mem h hx hy hz r)

end Arrays

variable (T : Table k) (s : T.Point)

theorem table_pull (g : Posn k) : T.read (T.act g⁻¹ s) = T.read s ∘ g :=
  funext (T.read_pull g s)

theorem normalized_table (q : Ordered (T.read s) x y z) :
    seen {0,1,RatFunc.X} (T.read (T.act (gT q.1)⁻¹ s)) := by
  rw [table_pull]
  exact q.normalized

theorem reference_table
    (tri : seen {0,1,RatFunc.X} (T.read (T.act (gT h)⁻¹ s)))
    (agrees : T.read (T.act (gT h)⁻¹ s) ((dT h).symm (D RatFunc.X)) =
              T.read (T.act (gT h)⁻¹ s) RatFunc.X) :
    seen (refSet D) (T.read (T.act (aT h)⁻¹ s)) := by
  rw [table_pull] at tri agrees ⊢
  exact reference h tri agrees

theorem table_middle :
    T.act (aT h)⁻¹ s = T.act (timesX * (dT h).toEquiv) (T.act (gT h)⁻¹ s) := by
  rw [← Equiv.Perm.mul_apply,← T.act_mul,factor_perm,mul_assoc (aT h),mul_inv_rev,
    mul_inv_cancel_left]

#print axioms factor_perm
#print axioms small_gT
#print axioms small_aT
#print axioms small_dT
#print axioms ref_mass
#print axioms array_gT
#print axioms normalized_table
#print axioms reference_table
#print axioms table_middle

end ConcreteF.SecondChart

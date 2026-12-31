import ChartOps
import LocalEightRules

/-!
# Finite chart transport

One constant quartet orders the tricolored triangle so its fourth
point has the color of the distinguished vertex. The new anchor is the
horizontal triangle, and the pulled-back law is correct on its finite list.
-/

open Set MeasureTheory Filter
open scoped Classical ENNReal
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.SecondChart
variable {k : Type*} [Field k] {w : k} {n e : ℕ}
variable {x y z : k × k} {μ : Mass k}
variable {S T : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}

def Ordered (χ : RatFunc k → Fin 4) (x y z : k × k) : Prop :=
  Good x y z ∧ seen {sec x, sec y, sec z} χ ∧ χ (fourth x y z) = χ (sec x)

theorem seen_three {o r s : RatFunc k} :
    seen {o,r,s} χ ↔ ({χ o,χ r,χ s} : Finset (Fin 4)) = {1,2,3} := by
  rw [seen_image,←Finset.coe_inj]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton]

private theorem three_distinct : ∀ a b c : Fin 4,
    ({a,b,c} : Finset (Fin 4)) = {1,2,3} → a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  decide +kernel

theorem pick (h : Good x y z) (q : QuartetsOn S χ)
    (hx : sec x ∈ S) (hy : sec y ∈ S) (hz : sec z ∈ S) (hp : fourth x y z ∈ S)
    (tr : seen {sec x,sec y,sec z} χ) :
    Ordered χ x y z ∨ Ordered χ y x z ∨ Ordered χ z y x := by
  obtain ⟨a,b,c⟩ := three_distinct _ _ _ (seen_three.mp tr)
  rcases q _ hy _ hx _ hz _ hp _ h.quartet (Ne.symm a) c b with e|e|e
  · refine Or.inr (Or.inl ⟨h.swap_left,?_,h.fourth_swap_left ▸ e⟩)
    rw [Finset.insert_comm]
    exact tr
  · exact Or.inl ⟨h,tr,e⟩
  · refine Or.inr (Or.inr ⟨h.swap_ends,?_,h.fourth_swap_ends ▸ e⟩)
    rw [show ({sec z,sec y,sec x} : Finset _) = {sec x,sec y,sec z} by ext; simp; tauto]
    exact tr

theorem pick_ops (h : Good x y z) (q : QuartetsOn S χ)
    (b : opSet w (n+9) ⊆ S) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z)
    (tr : seen {sec x,sec y,sec z} χ) :
    Ordered χ x y z ∨ Ordered χ y x z ∨ Ordered χ z y x := by
  have i := (opSet_mono w (show n+2 ≤ n+9 by omega)).trans b
  exact pick h q (i hx.sec_mem) (i hy.sec_mem) (i hz.sec_mem) (b (fourth_mem hx hy hz)) tr

theorem Ordered.normalized (s : Ordered χ x y z) :
    seen {0,1,RatFunc.X} (χ ∘ gT s.1) := by
  rw [seen_three]
  simp only [Function.comp_apply,gT_zero,gT_one,gT_X,s.2.2]
  rw [show ({χ (sec y),χ (sec z),χ (sec x)} : Finset _) =
      {χ (sec x),χ (sec y),χ (sec z)} by ext; simp; tauto]
  exact seen_three.mp s.2.1

theorem Ordered.displaced_color (s : Ordered χ x y z) :
    (χ ∘ gT s.1) (displaced (pole x y z)) = (χ ∘ gT s.1) RatFunc.X := by
  rw [Function.comp_apply,Function.comp_apply,gT_displaced,gT_X,s.2.2]

theorem pick_ae (law : CorrectOn μ S) (b : opSet w (n+9) ⊆ S) :
    ∀ᵐ c ∂μ, ∀ x y z : k × k, Good x y z → Bdd w n x → Bdd w n y → Bdd w n z →
      seen {sec x,sec y,sec z} c.val →
      Ordered c.val x y z ∨ Ordered c.val y x z ∨ Ordered c.val z y x := by
  filter_upwards [law.quartets] with c q
  exact fun _ _ _ h => pick_ops h q b

/-- The law is reindexed by composition with the chart on the right. -/
def read (g : Equiv.Perm (RatFunc k)) : ColorSpace k ≃ₜ ColorSpace k := rename g.symm

theorem read_at (g : Equiv.Perm (RatFunc k)) (c : ColorSpace k) :
    (read g c).val = c.val ∘ g := rfl

theorem read_seen (g : Equiv.Perm (RatFunc k)) (t : Finset (RatFunc k)) :
    seen t (χ ∘ g) ↔ seen (t.map g.toEmbedding) χ := by
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
    (seen_rename g t (χ ∘ g)).symm

theorem read_measurable (g : Equiv.Perm (RatFunc k)) :
    Measurable (read g) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ fun R => (measurable_pi_apply (g R)).comp measurable_subtype_coe

theorem read_preimage (g : Equiv.Perm (RatFunc k)) (t : Finset (RatFunc k)) :
    (read g) ⁻¹' (anchor t : Set (ColorSpace k)) = anchor (t.map g.toEmbedding) := by
  ext c
  exact read_seen g t

theorem read_correct (g : Equiv.Perm (RatFunc k))
    (eq : ∀ t : Finset (RatFunc k), H (t.map g.toEmbedding) = H t)
    (law : CorrectOn μ S) (sub : ∀ R ∈ T, g R ∈ S) :
    CorrectOn (μ.map (read g)) T := by
  intro t ht
  rw [Measure.map_apply (read_measurable _) (anchor_measurable t),read_preimage,
    law,eq]
  intro u hu
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hu
  exact sub r (ht hr)

theorem read_chart (h : Good x y z) (law : CorrectOn μ S)
    (sub : ∀ R ∈ T, gT h R ∈ S) : CorrectOn (μ.map (read (gT h))) T :=
  read_correct _ (gT_height h) law sub

theorem read_ops (h : Good x y z) (law : CorrectOn μ S)
    (sub : opSet w (n+e+9) ⊆ S) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    CorrectOn (μ.map (read (gT h))) (opSet w e) :=
  read_chart h law fun _ r => sub (gT_mem h hx hy hz r)

theorem read_inv_ops (h : Good x y z) (law : CorrectOn μ S)
    (sub : opSet w (n+e+11) ⊆ S) (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    CorrectOn (μ.map (read (gT h).symm)) (opSet w e) :=
  read_correct _ (inv_height h) law fun _ r => sub (gT_inv_mem h hx hy hz r)

theorem height_anchor (k : Type*) [Field k] :
    H ({0,1,RatFunc.X} : Finset (RatFunc k)) = 1 := by
  apply spine_height
  · simp
  all_goals simp

theorem height_child (h : Good x y z) :
    H {sec y,sec z,fourth x y z} = 1 := by
  have e := gT_height h {0,1,RatFunc.X}
  simpa [height_anchor] using e

theorem mass_child (h : Good x y z) (law : CorrectOn μ S)
    (sub : {sec y,sec z,fourth x y z} ⊆ S) :
    μ.real (anchor {sec y,sec z,fourth x y z}) = 1 :=
  (law.real sub).trans (height_child h)

#print axioms pick_ae
#print axioms Ordered.normalized
#print axioms read_ops
#print axioms read_inv_ops
#print axioms mass_child

end ConcreteF.SecondChart

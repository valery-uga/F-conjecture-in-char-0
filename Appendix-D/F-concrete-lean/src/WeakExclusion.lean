import Weak

/-!
# Uniform translation exclusion for a triangle with three side witnesses

The event is a union over all choices of tricolored triangle and all
off-side witnesses on the given list. There is no assumption of a
second representative of each color.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row
variable {k : Type*} [Field k] {w : k} {x d : ℕ}
  {o v h g : RatFunc k} {B : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}

def pairColor (j : Six) : Fin 4 :=
  if j.2 then (if j.1 = 2 then 2 else 3) else (if j.1 = 0 then 2 else 1)

def TestPair (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4)
    (h : RatFunc k) (r : Six → ↥B) : Prop :=
  (∀ j, χ (r j) = pairColor j) ∧ ∀ i, ¬runs (r (i,false)) h (r (i,true))

theorem from_spread (z : Physical.Spread B χ h) : ∃ r, TestPair B χ h r := by
  have e : ∀ i, Physical.Pair B χ h (pairColor (i,false)) (pairColor (i,true)) := by
    intro i
    fin_cases i
    · exact z.1
    · exact z.2.1
    · exact z.2.2
  have f (i) : ∃ a b : ↥B, χ a = pairColor (i,false) ∧
      χ b = pairColor (i,true) ∧ ¬runs a.val h b.val := by
    obtain ⟨a,ha,b,hb,u⟩ := e i
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,u⟩
  choose a b ca cb ne using f
  refine ⟨fun j => if j.2 then b j.1 else a j.1, ?_,ne⟩
  rintro ⟨i,_|_⟩
  · exact ca i
  exact cb i

theorem pair_witnessed (W : Six → Witness k k)
    (colors : ∀ j, (W j).c = pairColor j)
    (ne : ∀ i, (W (i,false)).r ≠ (W (i,true)).r) : Witnessed W := by
  have cover (c : Fin 4) (i : Fin 3) (q : names c (pairColor (i,false)) (pairColor (i,true))) :
      covers W c := ⟨(i,false),(i,true),ne i,by rw [colors,colors]; exact q⟩
  exact ⟨cover 1 0 (by unfold names; decide),cover 2 1 (by unfold names; decide),
    .inl (cover 3 2 (by unfold names; decide))⟩

theorem Coordinates.forPairs (coords : Coordinates w x o v h g B)
    {r : Six → ↥B} (hit : TestPair B χ h r) :
    ∃ W : Six → Witness k k, Marks w x o v h g W ∧
      ∀ (c : RatFunc k → Fin 4), TestPair B c h r →
        ∀ j, c (basePoint o v h (W j).r (W j).t) = (W j).c := by
  choose a t ar tr eq using fun j => coords.repr _ (r j).property
  let W := fun j => Witness.mk (Spot.mk (a j) (t j)) (pairColor j)
  have apart : ∀ i, (W (i,false)).r ≠ (W (i,true)).r := by
    intro i
    change a (i,false) ≠ a (i,true)
    intro e
    apply hit.2 i
    refine ⟨t (i,true)-t (i,false),?_⟩
    rw [←eq,←eq,basePoint,basePoint,e,map_sub]
    ring
  refine ⟨W,⟨coords.nonzero,coords.first,coords.second,coords.independent,
    coords.o_small,coords.v_small,coords.h_small,ar,tr,by decide,pair_witnessed _ (fun _ => rfl)
    apart⟩,?_⟩
  intro c hc i
  change c (basePoint o v h (a i) (t i)) = pairColor i
  rw [eq]
  exact hc.1 _

theorem pair_card (B : Finset (RatFunc k)) : Fintype.card (Six → ↥B) ≤ B.card^9 := by
  rw [Fintype.card_fun,Fintype.card_coe,show Fintype.card Six = 6 by decide]
  by_cases bz : B.card = 0
  · simp [bz]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [CharZero k] (T : Table k) {α : ℝ}

theorem spread_in_frame (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : ((B.card:ℝ)^9+1)/α ≤ (x:ℝ))
    (coords : Coordinates w x o v h g B)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : need x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Spread B (T.colors i) h) :
    TranslationExclusion T E₀ (requests w x h) α (rate x) := by
  let F := fun r i => TestPair B (T.colors i) h r
  have hI : ((Fintype.card (Six → ↥B):ℝ)+1)/α ≤ (x:ℝ) := by
    have hh : (Fintype.card (Six → ↥B):ℝ) ≤ (B.card:ℝ)^9 := by exact_mod_cast pair_card B
    have hp : 0 < α := ha.1
    apply le_trans _ inv
    gcongr
  obtain ⟨β,hβ,invβ,charge⟩ := split_budget ha hI
  refine exclusion_union T (F:=F) charge (fun i hi => from_spread (sub i hi)) ?_
  intro r
  by_cases ne : ∃ i, F r i
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨W,marks,seen⟩ := coords.forPairs hi
    exact translation_exclusion T hβ hx invβ marks test size hd identityPaint (F r)
      (fun b hb => seen _ hb)
  exact empty_exclusion T _ hβ.1 _ (not_exists.mp ne)

/-- The same depth and tolerance as for the nine-label certificate
already suffice for a positive side certificate. -/
theorem weak_exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : α⁻¹ ≤ (x:ℝ))
    (ng : g ≠ 0) (nh : h ≠ 0) (hf : h ∈ sectionPlane 0 g)
    (go : g ∈ opSet w x) (oo : o ∈ opSet w x) (ho : h ∈ opSet w x)
    (small : B ⊆ opSet w x) (frame : ∀ y ∈ B, y ∈ sectionPlane o g)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : maxCost x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Weak B (T.colors i)) :
    TranslationExclusion T E₀ (tests w x h) α (precisionAt x) := by
  have le := wide_bound hx
  obtain ⟨_,coords⟩ := uniform_coordinates ng nh hf go oo ho small frame le
  exact spread_in_frame T ha (by omega) (scalar_cost ha hx inv small) coords
    test size ((need_wide hx).trans hd) E₀ (fun i hi => (sub i hi).spread h)

theorem weak_linear (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x)
    (inv : α⁻¹ ≤ (x:ℝ))
    (nh : h ≠ 0) (hf : isSection h) (ho : h ∈ opSet w x)
    (small : B ⊆ opSet w x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hd : maxCost x ≤ d)
    (E₀ : T.Active → Prop) (sub : ∀ i, E₀ i → Physical.Weak B (T.colors i)) :
    TranslationExclusion T E₀ (tests w x h) α (precisionAt x) :=
  weak_exclusion T ha hx inv one_ne_zero nh ⟨h,hf,by simp⟩
    (opSet_one _ _) (opSet_zero _ _) ho small
    (fun y hy => ⟨y,linear y hy,by simp⟩) test size hd E₀ sub

#print axioms from_spread
#print axioms spread_in_frame
#print axioms weak_exclusion
#print axioms weak_linear
end ConcreteF.Row

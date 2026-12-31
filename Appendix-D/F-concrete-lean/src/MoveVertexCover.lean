import MoveVertexMass

/-!
# From the two transported estimates to actual pairs of inactive marks

All positive rows with a tricolored triangle are noncollinear. This
also discharges the noncollinearity condition on the two-ray lemma.
The finite sets are chosen before inspecting any of the colorings.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.MoveVertex

variable {k : Type*} [Field k] {N u d : ℕ} {w : k}
    {x y z : k × k} {g : Posn k} {B C D : Color}

theorem named.c_ne (h : named B C D) : C ≠ 0 :=
  (by decide +kernel : ∀ x y z : Fin 4,
    ({x,y,z} : Finset (Fin 4)) = {1,2,3} → y ≠ 0) _ _ _ h

theorem named.tri_seen (n : named B C D) {χ : RatFunc k → Color}
    (hc : triangle B C D x y z g χ) :
    seen (({sec x,sec y,sec z} : Finset (RatFunc k)).image g) χ := by
  rw [seen_image,← Finset.coe_image]
  have e : ({B,C,D} : Finset Color) = {1,2,3} := n
  simpa only [Finset.image_insert, Finset.image_singleton,hc.1,hc.2.1,hc.2.2,
    Finset.coe_insert,Finset.coe_singleton] using
    congrArg (fun s : Finset Color => (s : Set Color)) e

theorem sec_in_chart (hg : small w u g) (hx : Bdd w u x) (hd : 2*u+6 ≤ d) :
    g (sec x) ∈ opSet w d :=
  opSet_mono _ (by omega) (hg.act hx.sec_mem)

theorem height_on {x y z : k × k}
    (line : ∃ a : k, sec z = sec x + RatFunc.C a * (sec y - sec x)) :
    H {sec x,sec y,sec z} = 0 := by
  obtain ⟨a,eq⟩ := line
  simpa only [map_zero,map_one,zero_mul,one_mul,add_zero,add_sub_cancel,← eq]
    using on_line (sec x) (sec y - sec x) 0 1 a

theorem on_of_det (hxy : x.1 ≠ y.1) (hd : det x y z = 0) :
    ∃ a : k, sec z = sec x + RatFunc.C a * (sec y - sec x) := by
  refine ⟨(z.1-x.1)/(y.1-x.1),?_⟩
  have ne : (RatFunc.C (y.1-x.1) : RatFunc k) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr hxy.symm)
  rw [map_sub] at ne
  have he := congrArg (RatFunc.C : k → RatFunc k) hd
  simp only [det,map_sub,map_mul,map_zero] at he
  simp only [sec,lin,map_div₀,map_sub]
  field_simp
  linear_combination he

/-- Eligible pairs exclude x and the other already named vertex on each
of the two sides. -/
def usable (x y z : k × k) (N : ℕ) : Finset ((k × k) × (k × k)) :=
  ((side x y z N).erase y) ×ˢ ((side x z y N).erase z)

theorem usable_card (x y z : k × k) (N : ℕ) : (usable x y z N).card ≤ N^4 := by
  refine (Finset.card_le_card ?_).trans (pairs_card x y z N)
  exact Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _)

abbrev Programs (k : Type*) := ((k × k) × (k × k)) → Finset (k × k)

def initial (x y z : k × k) (N : ℕ) :=
  ({x,y,z} : Finset (k × k)) ∪ side x y z N ∪ side x z y N

def candidates (x y z : k × k) (N : ℕ) (P : Programs k) :=
  initial x y z N ∪ (usable x y z N).biUnion P

def miss (x : k × k) (g : Posn k) (B : Color) (F : Finset (k × k))
    (χ : RatFunc k → Color) : Prop :=
  ∀ a ∈ F, a ≠ x → χ (g (sec a)) ≠ B

theorem miss.mono {F G : Finset (k × k)} {χ : RatFunc k → Color}
    (h : miss x g B G χ) (sub : F ⊆ G) : miss x g B F χ :=
  fun a ha => h a (sub ha)

def fail (x y z : k × k) (g : Posn k) (B C D : Color)
    (F : Finset (k × k)) (χ : RatFunc k → Color) : Prop :=
  triangle B C D x y z g χ ∧ miss x g B F χ

def twoRayEvent (x y z : k × k) (g : Posn k) (B C D : Color)
    (P : Programs k) (q : (k × k) × (k × k)) (χ : RatFunc k → Color) : Prop :=
  triangle B C D x y z g χ ∧ χ (g (sec q.1)) = 0 ∧
    χ (g (sec q.2)) = 0 ∧ miss x g B (P q) χ

theorem initial_card (x y z : k × k) (N : ℕ) :
    (initial x y z N).card ≤ 3+2*N^2 := by
  have t : ({x,y,z} : Finset (k × k)).card ≤ 3 := by
    have a := Finset.card_insert_le x ({y,z} : Finset (k × k))
    have b := Finset.card_insert_le y ({z} : Finset (k × k))
    rw [Finset.card_singleton] at b
    omega
  rw [two_mul,←add_assoc]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add t (side_card x y z N))) (side_card x z y N))

theorem candidates_card {P : Programs k} {L : ℕ}
    (pc : ∀ q ∈ usable x y z N, (P q).card ≤ L) :
    (candidates x y z N P).card ≤ 3+2*N^2+N^4*L := by
  refine (Finset.card_union_le _ _).trans
    (Nat.add_le_add (initial_card x y z N) (Finset.card_biUnion_le.trans ?_))
  refine (Finset.sum_le_sum pc).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right L (usable_card _ _ _ _)

theorem candidates_depth (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    {P : Programs k} {b : ℕ} (hb : u+N+6 ≤ b)
    (pc : ∀ q ∈ usable x y z N, ∀ a ∈ P q, Bdd w b a) :
    ∀ a ∈ candidates x y z N P, Bdd w b a := by
  intro a ha
  rcases Finset.mem_union.mp ha with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact hx.mono (by omega)
        · exact hy.mono (by omega)
        · exact hz.mono (by omega)
      · exact (side_depth hx hy hz h).mono hb
    · exact (side_depth hx hz hy h).mono hb
  · obtain ⟨q,hq,hm⟩ := Finset.mem_biUnion.mp h
    exact pc q hq a hm

variable (T : Table k)

theorem not_line (test : T.tests w d) (hg : small w u g)
    (mx : g (sec x) ∈ opSet w d) (my : g (sec y) ∈ opSet w d)
    (mz : g (sec z) ∈ opSet w d) (n : named B C D)
    (i : T.Active) (hi : 0 < T.wt i)
    (tc : triangle B C D x y z g (T.colors i)) :
    ¬ ∃ a : k, sec z = sec x + RatFunc.C a * (sec y - sec x) := by
  intro hl
  let s : Finset (RatFunc k) := {sec x,sec y,sec z}
  have sub : s.image g ⊆ opSet w d := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact mx
    · exact my
    · exact mz
  have zz := T.law test (s.image g) sub
  rw [hg.height_image] at zz
  have eq : H s = 0 := height_on hl
  rw [eq] at zz
  have positive := Finset.single_le_sum
    (f := fun a => T.wt a * flag (seen (s.image g) (T.colors a)))
    (fun a _ => mul_nonneg (T.wt_nn a) (flag_nn _)) (Finset.mem_univ i)
  change T.wt i * flag (seen (s.image g) (T.colors i)) ≤
    mass T.wt (fun a => seen (s.image g) (T.colors a)) at positive
  rw [flag_true (n.tri_seen tc),mul_one,zz] at positive
  exact hi.not_ge positive

theorem inactive_or_all (test : T.tests w d)
    (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hd : 4*u+N+22 ≤ d)
    (n : named B C D) (hrxy : x.1 ≠ y.1) (i : T.Active) (hi : 0 < T.wt i)
    (tc : triangle B C D x y z g (T.colors i))
    (noneB : miss x g B (side x y z N) (T.colors i)) :
    allOn x y z g N C (T.colors i) ∨
      ∃ r ∈ (side x y z N).erase y, T.colors i (g (sec r)) = 0 := by
  by_cases hh : allOn x y z g N C (T.colors i)
  · exact Or.inl hh
  right
  unfold allOn at hh
  push Not at hh
  obtain ⟨r,hr,hc⟩ := hh
  have h0 : T.colors i (g (sec r)) = 0 := by
    rcases n.cases (T.colors i (g (sec r))) with e|e|e|e
    · exact e
    · exact (noneB r hr (Finset.mem_erase.mp hr).1 e).elim
    · exact (hc e).elim
    · have mr : g (sec r) ∈ opSet w d :=
        opSet_mono _ (by omega) (hg.act (side_depth hx hy hz hr).sec_mem)
      exact (not_line T test hg (sec_in_chart hg hx (by omega)) (sec_in_chart hg hy (by omega))
        mr n i hi ⟨tc.1,tc.2.1,e⟩ (side_on hrxy hr)).elim
  have ne : r ≠ y := by rintro rfl; exact n.c_ne (tc.2.1.symm.trans h0)
  exact ⟨r,Finset.mem_erase.mpr ⟨ne,hr⟩,h0⟩

theorem cover (test : T.tests w d)
    (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hd : 4*u+N+22 ≤ d)
    (n : named B C D) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    (P : Programs k) (i : T.Active) (hi : 0 < T.wt i)
    (f : fail x y z g B C D (candidates x y z N P) (T.colors i)) :
    (triangle B C D x y z g (T.colors i) ∧ allOn x y z g N C (T.colors i)) ∨
    (triangle B D C x z y g (T.colors i) ∧ allOn x z y g N D (T.colors i)) ∨
    ∃ q ∈ usable x y z N, twoRayEvent x y z g B C D P q (T.colors i) := by
  have fm := f.2
  have left : side x y z N ⊆ candidates x y z N P :=
    fun _ ha => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have right : side x z y N ⊆ candidates x y z N P :=
    fun _ ha => Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  rcases inactive_or_all T test hx hy hz hg hd n hxy i hi f.1 (fm.mono left) with a|a
  · exact Or.inl ⟨f.1,a⟩
  have swap : triangle B D C x z y g (T.colors i) :=
    ⟨f.1.1,f.1.2.2,f.1.2.1⟩
  rcases inactive_or_all T test hx hz hy hg hd n.swap hxz i hi swap (fm.mono right) with b|b
  · exact Or.inr (Or.inl ⟨swap,b⟩)
  obtain ⟨r,hr,h0⟩ := a
  obtain ⟨s,hs,h1⟩ := b
  have m : (r,s) ∈ usable x y z N := Finset.mem_product.mpr ⟨hr,hs⟩
  exact Or.inr (Or.inr ⟨(r,s),m,f.1,h0,h1,fm.mono
    (fun _ hu => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,m,hu⟩))⟩)

#print axioms not_line
#print axioms cover
#print axioms candidates_depth
#print axioms candidates_card
end ConcreteF.MoveVertex

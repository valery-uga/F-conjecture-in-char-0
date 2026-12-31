import MoveVertex

/-!
# The disjoint translated tests of Note K, Section 2

The common test on the enlarged table uses all three active colors
and excludes the root color. The height of its linear list is at
most one. None of the comparison maps is assumed to preserve the core.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.MoveVertex

abbrev Color := Fin 4
def named (B C D : Color) : Prop :=
  ({B,C,D} : Finset Color) = {1,2,3}

variable {B C D : Color}

theorem named.bc (h : named B C D) : B ≠ C :=
  (by decide +kernel : ∀ x y z : Fin 4,
    ({x,y,z} : Finset (Fin 4)) = {1,2,3} → x ≠ y) _ _ _ h

theorem named.swap (h : named B C D) : named B D C := by
  exact (by decide +kernel : ∀ x y z : Fin 4,
    ({x,y,z} : Finset (Fin 4)) = {1,2,3} →
    ({x,z,y} : Finset (Fin 4)) = {1,2,3}) _ _ _ h

theorem named.cases (h : named B C D) (c : Color) :
    c = 0 ∨ c = B ∨ c = C ∨ c = D :=
  (by decide +kernel : ∀ x y z a : Fin 4, ({x,y,z} : Finset (Fin 4)) =
    {1,2,3} → a = 0 ∨ a = x ∨ a = y ∨ a = z) _ _ _ _ h

theorem injection_bound {N : ℕ} {A J : Type*} [Fintype A] [Fintype J]
    (w : A → ℝ) (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (L : Fin N → A ↪ J) (wt : ∀ i a, u (L i a) = w a)
    (P : A → Prop) (Q : J → Prop)
    (disj : ∀ i j a b, P a → P b → L i a = L j b → i = j)
    (inc : ∀ i a, P a → Q (L i a)) :
    (N:ℝ) * mass w P ≤ mass u Q := by
  let f (t : Fin N × A) := L t.1 t.2
  let V := Finset.univ.filter fun t : Fin N × A => P t.2
  let g (b : J) := u b * flag (Q b)
  have inj : Set.InjOn f (V : Set (Fin N × A)) := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb e
    have he : L i a = L j b := e
    have ij := disj i j a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he
    subst j
    exact Prod.ext rfl ((L i).injective he)
  calc
    _ = ∑ t : Fin N × A, w t.2 * flag (P t.2) := by
      rw [Fintype.sum_prod_type]
      change _ = ∑ _ : Fin N, mass w P
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = ∑ t ∈ V, w t.2 := by
      unfold V
      rw [Finset.sum_filter]
      simp only [flag,mul_ite,mul_one,mul_zero]
    _ = ∑ t ∈ V, g (f t) := by
      apply Finset.sum_congr rfl
      rintro ⟨i,a⟩ h
      have e : P a := (Finset.mem_filter.mp h).2
      change w a = u (L i a) * flag (Q (L i a))
      rw [wt,flag_true (inc i a e),mul_one]
    _ = ∑ t ∈ V.image f, g t := (Finset.sum_image inj).symm
    _ ≤ ∑ t, g t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => mul_nonneg (hu t) (flag_nn _))
    _ = _ := rfl

variable {k : Type*} [Field k] {N u d : ℕ} {w : k}
    {x y z : k × k} {g : Posn k}

def triangle (B C D : Color) (x y z : k × k) (g : Posn k)
    (c : RatFunc k → Color) : Prop :=
  c (g (sec x)) = B ∧ c (g (sec y)) = C ∧ c (g (sec z)) = D

def allOn (x y z : k × k) (g : Posn k) (N : ℕ) (C : Color)
    (c : RatFunc k → Color) : Prop :=
  ∀ a ∈ side x y z N, c (g (sec a)) = C

def list (x y z : k × k) (N : ℕ) : Finset (RatFunc k) :=
  insert (sec z) (Finset.univ.image fun i : Fin N => sec (orbit x y z i))

theorem height_list (x y z : k × k) (N : ℕ) : H (list x y z N) ≤ 1 := by
  let P := list x y z N
  have hl : inPlane (fun a : ↥P => a.val) := by
    refine ⟨0,1,one_ne_zero,fun a => ⟨a.val,?_,by simp⟩⟩
    obtain ⟨a,ha⟩ := a
    rcases Finset.mem_insert.mp ha with he|he
    · subst a
      exact ⟨z.1,z.2,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact ⟨(orbit x y z i).1,(orbit x y z i).2,rfl⟩
  have q := hl.le Finset.univ
  have e : (Finset.univ.image (fun a : ↥P => a.val)) = P := by ext; simp
  rw [e] at q
  unfold H
  exact_mod_cast q

theorem list_mem (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hd : 4*u+N+22 ≤ d) :
    (list x y z N).image g ⊆ opSet w d := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
  rcases Finset.mem_insert.mp ha with e|e
  · subst a
    exact opSet_mono _ (by omega) (hg.act hz.sec_mem)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
  exact opSet_mono _ (by omega) (hg.act (orbit_depth hx hy hz i).sec_mem)

theorem see_list (n : named B C D) (hN : 2 ≤ N)
    (c : RatFunc k → Color) (i : Fin N)
    (hi : c (g (sec (orbit x y z i))) = B)
    (hz : c (g (sec z)) = D)
    (ho : ∀ j : Fin N, i ≠ j → c (g (sec (orbit x y z j))) = C) :
    seen ((list x y z N).image g) c := by
  rw [seen_image]
  have he : ({B,C,D} : Set Color) = {1,2,3} := by
    simpa only [Finset.coe_insert,Finset.coe_singleton] using
      congrArg (fun s : Finset Color => (s : Set Color)) n
  rw [← he]
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_insert.mp ha with e|e
    · subst a; simp only [hz]; simp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp e
    by_cases eq : i=j
    · subst j; simp only [hi]; simp
    · simp only [ho j eq]; simp
  · have all (j : Fin N) : g (sec (orbit x y z j)) ∈ (list x y z N).image g :=
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    obtain ⟨j,ne⟩ : ∃ j : Fin N, i ≠ j := by
      by_cases t : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun e => by have q := congrArg Fin.val e; simp [t] at q⟩
      · exact ⟨⟨0,by omega⟩,fun e => t (congrArg Fin.val e)⟩
    intro a ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨_,all i,hi⟩
    · exact ⟨_,all j,ho j ne⟩
    · exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),hz⟩

variable [CharZero k]
variable (T : Table k)

theorem mass_allOn (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hd : 4*u+N+22 ≤ d) (hN : 2 ≤ N)
    (n : named B C D) (hxz : x.1 ≠ z.1) :
    mass T.wt (fun a => triangle B C D x y z g (T.colors a) ∧
      allOn x y z g N C (T.colors a)) ≤ 2/(N:ℝ) := by
  let moveAt := conjugate g x y z (N:=N)
  have hmove (i : Fin N) : small w d (moveAt i) :=
    (conjugate_small hg hx hy hz i).mono hd
  let L (i : Fin N) := T.inject (hmove i)
  let c := T.χ (T.expand w d)
  let P (a : T.Active) := triangle B C D x y z g (T.colors a) ∧
      allOn x y z g N C (T.colors a)
  have tr (i : Fin N) (a : T.Active) (r : RatFunc k) :
      c (L i a) (g (move x y z i r)) = T.colors a (g r) := by
    change T.χ _ (T.inject _ a) (g (move x y z i r)) = _
    rw [T.inject_color, ← conjugate_apply]
    simp [moveAt]
  have self (i : Fin N) (a : T.Active) (ha : P a) :
      c (L i a) (g (sec (orbit x y z i))) = B := by
    rw [← move_orbit,tr]
    exact ha.1.1
  have other (i : Fin N) (a : T.Active) (ha : P a) (j : Fin N) (ij : i ≠ j) :
      c (L i a) (g (sec (orbit x y z j))) = C := by
    rw [← move_probe x y z i j,tr]
    exact ha.2 _ (probe_mem hxz y ij)
  have out (i : Fin N) (a : T.Active) (ha : P a) :
      c (L i a) (g (sec z)) = D := by
    have e := tr i a (sec z)
    rw [move_fix] at e
    exact e.trans ha.1.2.2
  have ne : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ ne,mul_comm]
  apply le_trans (injection_bound T.wt (T.W (T.expand w d)) (T.W_nn _) L
    (fun i => T.inject_wt (hmove i)) P (fun b => seen ((list x y z N).image g) (c b)) ?_ ?_)
  · refine (T.expanded_seen test size _ (list_mem hx hy hz hg hd)).trans ?_
    rw [hg.height_image]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (height_list x y z N) (by norm_num : (0:ℝ) ≤ 2)
  · intro i j a b ha hb e
    by_contra hij
    have h := other i a ha j hij
    rw [e,self j b hb] at h
    exact n.bc h
  · intro i a ha
    exact see_list n hN (c (L i a)) i (self i a ha) (out i a ha) (other i a ha)

#print axioms injection_bound
#print axioms height_list
#print axioms mass_allOn
end ConcreteF.MoveVertex

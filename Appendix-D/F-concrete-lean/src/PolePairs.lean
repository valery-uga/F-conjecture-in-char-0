import PoleAffine

/-!
# Budget for the two-point transports

All candidate offsets and the original pole have depth b. Including
sums costs one operation and adding the origin costs one more. The
slope and intercept of the unique affine map then cost at most four.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.ManyPole

variable {k : Type*} [Field k] {w c : k} {b N : ℕ} {s : Fin N → k}

theorem short (hc : RatFunc.C c ∈ opSet w b)
    (hs : ∀ i, RatFunc.C (s i) ∈ opSet w b) {d : k} (hd : d ∈ indices s) :
    RatFunc.C (c+d) ∈ opSet w (b+2) := by
  rw [map_add]
  refine opSet_add (opSet_mono _ (Nat.le_succ _) hc) ?_
  rcases Finset.mem_insert.mp hd with rfl|h
  · rw [map_zero]
    exact opSet_zero _ _
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact opSet_mono _ (Nat.le_succ _) (hs i)
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
  rw [map_add]
  exact opSet_add (hs i) (hs j)

theorem affine_pair {d e a t : k} (hd : RatFunc.C d ∈ opSet w b)
    (he : RatFunc.C e ∈ opSet w b) (ha : RatFunc.C a ∈ opSet w b)
    (ht : RatFunc.C t ∈ opSet w b) (de : d ≠ e) (at' : a ≠ t) :
    ∃ (r : kˣ) (v : k), RatFunc.C r.val ∈ opSet w (b+4) ∧ RatFunc.C v ∈ opSet w (b+4) ∧
        r.val * d + v = a ∧ r.val * e + v = t := by
  let r := Units.mk0 ((t-a)/(e-d)) (div_ne_zero (sub_ne_zero.mpr at'.symm) (sub_ne_zero.mpr de.symm))
  have hr : RatFunc.C r.val ∈ opSet w (b+2) := by
    change RatFunc.C ((t-a)/(e-d)) ∈ _
    rw [map_div₀,map_sub,map_sub]
    exact opSet_div (opSet_sub ht ha) (opSet_sub he hd)
  refine ⟨r,a-r.val*d,opSet_mono _ (by omega) hr,?_,by ring,?_⟩
  · rw [map_sub,map_mul]
    exact opSet_sub (opSet_mono _ (by omega : b ≤ b+3) ha)
      (opSet_mul hr (opSet_mono _ (by omega) hd))
  have eq : r.val*(e-d) = t-a := div_mul_cancel₀ _ (sub_ne_zero.mpr de.symm)
  linear_combination eq

def depth (D u n : ℕ) := D + n*(u+2)

theorem depth_more (D u n : ℕ) : depth D u (n+1) = u + depth D u n + 2 := by
  unfold depth
  ring

theorem depth_mono (D u : ℕ) {n j : ℕ} (le : n ≤ j) : depth D u n ≤ depth D u j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

variable {T : Table k} {m : Posn k} {p : Paint} {D u : ℕ} {ρ : ℝ} {f : T.Point → ℝ}

def tests (T : Table k) (m : Posn k) (p : Paint) (w c : k) (D u n : ℕ) (d : k) :=
  clear T m p w (depth D u n) (c+d)

def near (T : Table k) (m : Posn k) (w : k) (u : ℕ) (f : T.Point → ℝ) (ρ : ℝ) :=
  ∀ (r : kˣ) (v : k), RatFunc.C r.val ∈ opSet w u → RatFunc.C v ∈ opSet w u →
    rootNorm T (shift T (change m r v) f - f) ≤ ρ/2

theorem move_pair (hc : RatFunc.C c ∈ opSet w b)
    (hs : ∀ i, RatFunc.C (s i) ∈ opSet w b)
    (dr : near T m w (b+6) f ρ) {d e a t : k}
    (hd : d ∈ indices s) (he : e ∈ indices s) (de : d ≠ e)
    (ha : a ∈ indices s) (ht : t ∈ indices s) (neq : a ≠ t) :
    ∃ g : Posn k, rootNorm T (shift T g f - f) ≤ ρ/2 ∧
      ∀ n x, tests T m p w c D (b+6) (n+1) d x ∧ tests T m p w c D (b+6) (n+1) e x →
        tests T m p w c D (b+6) n a (T.act g⁻¹ x) ∧ tests T m p w c D (b+6) n t (T.act g⁻¹ x) := by
  obtain ⟨r,v,sr,sv,m1,m2⟩ := affine_pair (short hc hs hd) (short hc hs he) (short hc hs ha)
    (short hc hs ht) (fun h => de (add_left_cancel h)) (fun h => neq (add_left_cancel h))
  refine ⟨change m r v,dr r v sr sv,?_⟩
  intro n x h
  unfold tests at *
  rw [depth_more] at h
  exact ⟨advance sr sv m1 h.1,advance sr sv m2 h.2⟩

#print axioms move_pair
end ConcreteF.ManyPole

import TagRowLocal

/-! Supply the entire core hypothesis after any bounded change of chart. -/
open scoped Classical BigOperators
open RationalSections RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Pencil
set_option maxRecDepth 4600
set_option maxHeartbeats 800000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP
variable {k : Type*} [Field k] {T : Table k} {g : Posn k} {w : k} {n u d : ℕ}

theorem frame_leak (g a : Posn k) (T : Table k) :
    ((frame T g).core.filter (fun x => a*x ∉ (frame T g).core)).card ≤
      (T.core.filter (fun x => (g*a*g⁻¹)*x ∉ T.core)).card := by
  apply Finset.card_le_card_of_injOn (fun x => g*x) _ (Equiv.mulLeft g).injective.injOn
  intro x hx
  obtain ⟨mem,off⟩ := Finset.mem_filter.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
  simp only [mul_inv_cancel_left]
  refine Finset.mem_filter.mpr ⟨hy,fun h => off ?_⟩
  exact Finset.mem_image.mpr ⟨_,h,by simp [mul_assoc]⟩

theorem frame_boundary (hg : small w u g) (lim : n+3*u+16 ≤ d) (b : T.Boundary w d) :
    (frame T g).Boundary w n := by
  let c := fun a : Posn k => g*a*g⁻¹
  have inj : Function.Injective c := fun _ _ eq => mul_left_cancel (mul_right_cancel eq)
  have sub : (pool w n).image c ⊆ pool w d := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact mem_pool.mpr (((hg.mul (mem_pool.mp ha)).mul hg.inv).mono (by omega))
  let leak := fun a : Posn k => (T.core.filter (fun x => a*x ∉ T.core)).card
  have z : ∑ a ∈ pool w n, leak (c a) ≤ ∑ a ∈ pool w d, leak a := by
    rw [←Finset.sum_image (f := leak) inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  unfold Table.Boundary
  rw [frame_card]
  exact (Nat.mul_le_mul (by omega : n ≤ d)
    ((Finset.sum_le_sum (fun a _ => frame_leak g a T)).trans z)).trans b

theorem relax_size {a b m n : ℕ} (ab : a ≤ b) (h : b*m ≤ (b+1)*n) :
    a*m ≤ (a+1)*n := by
  rcases le_total m n with le|le
  · exact Nat.mul_le_mul (Nat.le_succ _) le
  have r := Nat.mul_le_mul_left (b-a) le
  rw [Nat.sub_mul,Nat.sub_mul] at r
  rw [Nat.add_mul,one_mul] at h ⊢
  have h1 := Nat.mul_le_mul_right m ab
  have h2 := Nat.mul_le_mul_right n ab
  omega

theorem core_in_frame {T : Table Ground} {g : Posn Ground}
    (hg : small omegaK u g) (lim : actionDepth+3*u+16 ≤ d)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (size : (T.expand omegaK d).card ≤ 2*T.core.card)
    (tight : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card) :
    Core (frame T g) := by
  refine ⟨frame_tests hg lim test,frame_boundary hg lim bd,frame_size hg lim size,?_⟩
  rw [frame_card]
  have sub := Finset.card_le_card_of_injOn (fun x => g*x)
    (fun _ h => frame_inc (T:=T) hg lim h) (Equiv.mulLeft g).injective.injOn
  exact (Nat.mul_le_mul_left _ sub).trans (relax_size (by omega) tight)

#print axioms core_in_frame
end ConcreteF.Pencil

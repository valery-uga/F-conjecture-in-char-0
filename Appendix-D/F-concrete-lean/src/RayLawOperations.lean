import RayLawDefs
import MarksOps
import RayMatrixDefs

/-! # Scalar images, independent pairs, and quotients with exact expectations -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.RayLaw.Law

variable {k I : Type*} [Zero k] [Fintype I]

def atoms (v : I → k) (q : I → ℝ) (t : ↥(Finset.univ.image v)) :=
  mass q (fun i => v i = t.val)

omit [Zero k] in
theorem atoms_avg (v : I → k) (q : I → ℝ) (f : k → ℝ) :
    wgt (atoms v q) (fun i => f i.val) = wgt q (fun i => f (v i)) := by
  simp only [atoms,wgt,mass,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let t : ↥(Finset.univ.image v) := ⟨v i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
  · rw [flag_true (show v i = t.val from rfl),one_mul]
  intro s _ ne
  rw [flag_false (show v i ≠ s.val from fun e => ne (Subtype.ext e.symm)),zero_mul,mul_zero]

def ofAtoms (v : I → k) (q : I → ℝ) (law : IsLaw q) (nz : ∀ i, v i ≠ 0) : Law k where
  support := Finset.univ.image v
  p := atoms v q
  law := by
    refine ⟨fun _ => mass_nn law.nn _,?_⟩
    simpa only [wgt,mul_one] using (atoms_avg v q (fun _ => 1)).trans (law.const _)
  nz := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact nz i

variable (L M : Law k)

def map (v : k → k) (nz : ∀ a ∈ L.support, v a ≠ 0) : Law k :=
  ofAtoms (fun i : ↥L.support => v i.val) L.p L.law (fun i => nz i.val i.property)

theorem map_avg (v : k → k) (nz : ∀ a ∈ L.support, v a ≠ 0) (f : k → ℝ) :
    (L.map v nz).avg f = L.avg (fun a => f (v a)) :=
  atoms_avg (fun i : ↥L.support => v i.val) L.p f

theorem map_mem (v : k → k) (nz : ∀ a ∈ L.support, v a ≠ 0) {x : k} :
    x ∈ (L.map v nz).support ↔ ∃ a ∈ L.support, v a = x := by
  simp [map,ofAtoms]

private theorem joint :
    IsLaw (fun i : ↥L.support × ↥M.support => L.p i.1 * M.p i.2) := by
  refine ⟨fun i => mul_nonneg (L.law.nn _) (M.law.nn _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,M.law.total,mul_one,L.law.total]

def pair (v : k → k → k) (nz : ∀ a ∈ L.support, ∀ b ∈ M.support, v a b ≠ 0) : Law k :=
  ofAtoms (fun i : ↥L.support × ↥M.support => v i.1.val i.2.val) _ (joint L M)
    (fun i => nz _ i.1.property _ i.2.property)

theorem pair_avg (v : k → k → k) (nz : ∀ a ∈ L.support, ∀ b ∈ M.support, v a b ≠ 0)
    (f : k → ℝ) :
    (L.pair M v nz).avg f = L.avg (fun a => M.avg (fun b => f (v a b))) := by
  refine (atoms_avg (fun i : ↥L.support × ↥M.support => v i.1.val i.2.val)
    (fun i => L.p i.1 * M.p i.2) f).trans ?_
  simp only [avg,wgt,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem pair_mem (v : k → k → k) (nz : ∀ a ∈ L.support, ∀ b ∈ M.support, v a b ≠ 0)
    {x : k} : x ∈ (L.pair M v nz).support ↔ ∃ a ∈ L.support, ∃ b ∈ M.support, v a b = x := by
  simp [pair,ofAtoms]

section
variable {K : Type*} [Field K] (A B : Law K)

def quotient : Law K := A.pair B (· / ·) (fun _ ha _ hb => div_ne_zero (A.nz _ ha) (B.nz _ hb))

theorem quotient_avg (f : K → ℝ) :
    (A.quotient B).avg f = A.avg (fun a => B.avg (fun b => f (a/b))) :=
  A.pair_avg _ _ _ _

theorem quotient_mem {x : K} :
    x ∈ (A.quotient B).support ↔ ∃ a ∈ A.support, ∃ b ∈ B.support, a/b = x :=
  A.pair_mem _ _ _

theorem quotient_depth {w : K} {u : ℕ}
    (hA : ∀ a ∈ A.support, RatFunc.C a ∈ opSet w u)
    (hB : ∀ b ∈ B.support, RatFunc.C b ∈ opSet w u) :
    ∀ x ∈ (A.quotient B).support, RatFunc.C x ∈ opSet w (u+1) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := (A.quotient_mem B).mp hx
  rw [map_div₀]
  exact opSet_div (hA a ha) (hB b hb)

#print axioms quotient_avg
#print axioms quotient_depth
end
end ConcreteF.RayLaw.Law

namespace ConcreteF.RayMatrix
open ConcreteF.RayLaw

theorem Scale.quotient {k : Type*} [Field k] {L : Law k} {ε : ℝ} {r : k}
    (h : Scale L ε r) (M : Law k) : Scale (L.quotient M) ε r := by
  intro f hf
  rw [Law.quotient_avg,Law.quotient_avg]
  have q := h (fun a => M.avg (fun b => f (a/b))) (fun _ => M.avg_abs_le (fun _ _ => hf _))
  simpa only [mul_div_assoc] using q

#print axioms Scale.quotient
end ConcreteF.RayMatrix

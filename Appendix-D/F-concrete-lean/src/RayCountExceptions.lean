import RayCountEnd
import RayPatternIndices

/-!
# Obtaining the per-direction exceptions from the scalar bound at 0,1

Both center choices are tested on the same level of scalar laws.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.RayInitial
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayLaw (Law)
open ConcreteF.RayMatrix (Scale)
open ConcreteF.RayPattern (Eligible index_mem)
noncomputable section
namespace ConcreteF.RayCount
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def swap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem swapped (x : Fin 4) : swap x = 3 ↔ x = 2 := by
  have s : swap 2 = 3 := by simp [swap]
  exact ⟨fun e => swap.injective (e.trans s.symm),fun h => h.symm ▸ s⟩

variable {T : Table Ground} {H R Q Y Z : Law Ground} {p : Paint}
    {V A : Finset Ground} {η δ ε κ : ℝ} {a b e : ℕ}

/-- The larger-table hypotheses for the two comparison laws in Note D.
The unused reciprocal at i=0 is excluded by construction. -/
structure ThirdTests (T : Table Ground) (H R Q Y Z : Law Ground) (p : Paint)
    (V A : Finset Ground) (b : ℕ) (η δ ε : ℝ) : Prop where
  dp : 0 < δ
  fine : δ+ε ≤ η
  tiny : 10*δ^6 ≤ δ
  ym : ∀ r ∈ R.support, Scale Y ε r⁻¹
  zm : ∀ r ∈ R.support, Scale Z ε r
  yc : ∀ i ∈ RayPattern.indices (indices V) 1, ∀ hi : i ≠ 0,
    rowControl T H R Q (recip Y hi) p b A 0 1 0 2 δ
  yd : ∀ i ∈ RayPattern.indices (indices V) 0, ∀ hi : i ≠ 0,
    rowControl T H R Q (recip Y hi) p b A 0 1 1 3 δ
  zc : rowControl T H R Q Z p b A 0 1 0 2 δ
  zd : rowControl T H R Q Z p b A 0 1 1 3 δ

def eligibleC (T : Table Ground) (H Y Z : Law Ground) (p : Paint)
    (V : Finset Ground) (a : ℕ) (η : ℝ) (j : Rows T a H) :=
  Eligible (swap ∘ read T a H p j) j.2.val 1 Y Z η (RayPattern.indices (indices V) 1)

def eligibleD (T : Table Ground) (H Y Z : Law Ground) (p : Paint)
    (V : Finset Ground) (a : ℕ) (η : ℝ) (j : Rows T a H) :=
  Eligible (read T a H p j) j.2.val 0 Y Z η (RayPattern.indices (indices V) 0)

theorem ThirdTests.right (t : ThirdTests T H R Q Y Z p V A b η δ ε)
    (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e)
    (room : e+4+(e+4)+8+a+4 ≤ b)
    (l : Ground) (hl : l ∈ indices V) (ne : l ≠ 0) :
    mass (weight T a H) (fun j => Euv A 0 l (read T a H p j) ∧
        richRow T H Q p A a η 3 j l ∧
        ¬eligibleD T H Y Z p V a η j ((-1)/(l-0))) ≤ δ := by
  have mi := index_mem hl ne
  have nz := (RayPattern.index_spec mi).1
  have which : (0:Ground)-1/((-1)/(l-0)) = l := by field_simp; ring
  have z : RatFunc.C (0:Ground) ∈ opSet omegaK (e+2) := by
    rw [map_zero]; exact opSet_zero _ _
  have ll := idx_depth dirs l hl
  let F := T.expand omegaK a
  let E := fun j => Euv A 0 l (p.val ∘ T.χ F j)
  let col := fun j => p.val ∘ T.χ F j
  have cy := control_second T H R Q _ p z ll room ne.symm (t.yd _ mi nz)
  have cz := control_second T H R Q _ p z ll room ne.symm t.zd
  have iy : Control (T.W F) H R Q (recip Y nz) E
      (fun j => indicator (col j) (0-1/((-1)/(l-0))) 3) δ := by
    rw [which]; exact cy
  have iz : Control (T.W F) H R Q Z E
      (fun j => indicator (col j) (0-1/((-1)/(l-0))) 3) δ := by
    rw [which]; exact cz
  have h := RayInitial.exception (A:=A) (χ:=col) (T.W_nn F) nz mi
    t.dp t.fine t.tiny t.ym t.zm iy iz
  rw [which] at h
  exact h

theorem ThirdTests.left (t : ThirdTests T H R Q Y Z p V A b η δ ε)
    (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e)
    (room : e+4+(e+4)+8+a+4 ≤ b)
    (l : Ground) (hl : l ∈ indices V) (ne : l ≠ 1) :
    mass (weight T a H) (fun j => Euv A l 1 (read T a H p j) ∧
        richRow T H Q p A a η 2 j l ∧
        ¬eligibleC T H Y Z p V a η j ((-1)/(l-1))) ≤ δ := by
  have mi := index_mem hl ne
  have nz := (RayPattern.index_spec mi).1
  have which : (1:Ground)-1/((-1)/(l-1)) = l := by
    field_simp [sub_ne_zero.mpr ne]
    ring
  have o : RatFunc.C (1:Ground) ∈ opSet omegaK (e+2) := by
    rw [map_one]; exact opSet_one _ _
  have ll := idx_depth dirs l hl
  let F := T.expand omegaK a
  let E := fun j => Euv A l 1 (p.val ∘ T.χ F j)
  let col := fun j => swap ∘ (p.val ∘ T.χ F j)
  have cy := control_first T H R Q _ p ll o room ne (t.yc _ mi nz)
  have cz := control_first T H R Q _ p ll o room ne t.zc
  have changeColor :
      (fun j => indicator (col j) (1-1/((-1)/(l-1))) 3) =
        (fun j s => flag (p.val (T.χ F j (ray l s)) = 2)) := by
    rw [which]
    funext j s
    simp only [indicator,col,Function.comp_apply,swapped,ray,RayPattern.axis]
  have iy : Control (T.W F) H R Q (recip Y nz) E
      (fun j => indicator (col j) (1-1/((-1)/(l-1))) 3) δ := by
    rw [changeColor]; exact cy
  have iz : Control (T.W F) H R Q Z E
      (fun j => indicator (col j) (1-1/((-1)/(l-1))) 3) δ := by
    rw [changeColor]; exact cz
  have h := RayInitial.exception (A:=A) (χ:=col) (T.W_nn F) nz mi
    t.dp t.fine t.tiny t.ym t.zm iy iz
  rw [which] at h
  have eq (j : Rows T a H) :
      richRow T H Q p A a η 2 j l =
       rich A Q η 3 j.2.val (fun s => col j.1 (RatFunc.C s * RayPattern.axis l)) := by
    simp only [richRow,richAt,rich,RayInitial.read,col,F,Function.comp_apply,swapped,ray,RayPattern.axis]
  simp only [eq]
  exact h

#print axioms ThirdTests.left
#print axioms ThirdTests.right
end ConcreteF.RayCount

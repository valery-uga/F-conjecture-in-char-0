import StarsProfileLaw

/-! # One-row and two-row moments for the random transversal -/

open scoped Classical BigOperators
open Function
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

set_option maxHeartbeats 800000

variable {B H k D : Type*} [Field k]
variable (r : H → k) (x : D → k) (X : H → k → B → Fin 4)

def bit (i : H) (c : Fin 4) (t : k) (b : B) := flag (X i t b = c)

variable [Fintype D] (q : D → ℝ)

def avgBit (i : H) (c : Fin 4) (t : k) (b : B) :=
  wgt q (fun d => bit X i c (t + x d) b)

def profile (i : H) (c : Fin 4) (b : B) := avgBit x X q i c 0 b

theorem avgBit_Icc (hq : IsLaw q) (i : H) (c : Fin 4) (t : k) (b : B) :
    avgBit x X q i c t b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨wgt_nn hq.nn (fun _ => flag_nn _), hq.le fun _ => flag_le _⟩

theorem profile_Icc (hq : IsLaw q) (i : H) (c : Fin 4) (b : B) :
    profile x X q i c b ∈ Set.Icc (0:ℝ) 1 := avgBit_Icc x X q hq i c 0 b

variable [Fintype H]

def lineBit (c : Fin 4) (u : Config H D) (i : H) (b : B) :=
  bit X i c (line r x i u) b

omit [Fintype D] in
theorem lineBit_binary (c : Fin 4) (u : Config H D) (i : H) (b : B) :
    lineBit r x X c u i b = 0 ∨ lineBit r x X c u i b = 1 := by
  unfold lineBit bit flag
  split <;> simp

theorem one_factor (hr : Injective r) (hq : IsLaw q)
    {i j : H} (ne : i ≠ j) (c : Fin 4) (b : B) :
    wgt (iid (H × H) q) (fun u => lineBit r x X c u i b) =
      wgt (iid (H × H) q) fun u => avgBit x X q i c (rest r x i j u) b := by
  rw [iid_replace hq (i,j)]
  apply wgt_congr
  intro u
  apply wgt_congr
  intro d
  rw [lineBit,line_replace hr x ne]

theorem two_factor (hr : Injective r) (hq : IsLaw q)
    {i j : H} (ne : i ≠ j) (c d : Fin 4) (b : B) :
    wgt (iid (H × H) q) (fun u => lineBit r x X c u i b * lineBit r x X d u j b) =
      wgt (iid (H × H) q) fun u =>
        avgBit x X q i c (rest r x i j u) b * avgBit x X q j d (rest r x j i u) b := by
  rw [iid_replace_two hq (i,j) (j,i)]
  apply wgt_congr
  intro u
  rw [avgBit,avgBit,← wgt_mul]
  apply wgt_congr
  intro s
  rw [← mul_wgt]
  apply wgt_congr
  intro t
  have e : (i,j) ≠ (j,i) := fun h => ne (Prod.mk.inj h).1
  rw [lineBit,line_ignores,line_replace hr x ne,lineBit,update_comm e,line_ignores,
    line_replace hr x ne.symm]

variable [Fintype B]

/-- The shifts here are the residual affine outputs, computable
without the weights of the selected average. -/
def GoodRests (μ : B → ℝ) (e : ℝ) : Prop :=
  ∀ i j : H, i ≠ j → ∀ c : Fin 4, ∀ u : Config H D,
    wgt μ (fun b => |avgBit x X q i c (rest r x i j u) b - profile x X q i c b|) ≤ e

theorem single_moment (hr : Injective r) (hq : IsLaw q)
    (μ : B → ℝ) (hn : ∀ b, 0 ≤ μ b) {e : ℝ} (good : GoodRests r x X q μ e)
    [Nontrivial H] (c : Fin 4) (i : H) :
    wgt μ (fun b => |wgt (iid (H × H) q) (fun u => lineBit r x X c u i b)
      - profile x X q i c b|) ≤ e := by
  obtain ⟨j,ne⟩ := exists_ne i
  simp only [one_factor r x X q hr hq ne.symm]
  exact avg_L1 μ hn _ (iid_law _ hq)
    (fun u => avgBit x X q i c (rest r x i j u))
    (profile x X q i c) (good i j ne.symm c)

theorem pair_moment (hr : Injective r) (hq : IsLaw q)
    (μ : B → ℝ) (hn : ∀ b, 0 ≤ μ b) {e : ℝ} (good : GoodRests r x X q μ e)
    (c d : Fin 4) (i j : H) (ne : i ≠ j) :
    wgt μ (fun b =>
      |wgt (iid (H × H) q) (fun u => lineBit r x X c u i b * lineBit r x X d u j b)
       - profile x X q i c b * profile x X q j d b|) ≤ 2*e := by
  simp only [two_factor r x X q hr hq ne]
  rw [two_mul]
  refine avg_L1 μ hn _ (iid_law _ hq)
    (fun u b => avgBit x X q i c (rest r x i j u) b * avgBit x X q j d (rest r x j i u) b)
    (fun b => profile x X q i c b * profile x X q j d b) ?_
  intro u
  exact pair_L1 μ hn (avgBit_Icc x X q hq _ _ _) (profile_Icc x X q hq _ _)
    (good i j ne c u) (good j i ne.symm d u)

#print axioms single_moment
#print axioms pair_moment
end ConcreteF.Row

import ChildSamples

/-!
# A nonconstant endpoint color and a horizontal repeat of the fourth

These two marks, together with 0, 1 and X, supply all three exits in
the normalized chart. The colors may have any active naming.
-/
open scoped Classical
open ConcreteF.Windows ConcreteF.Physical ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Child

variable {D d : ℕ} {χ : RatFunc Ground → Fin 4}

def nonconstant (r : RatFunc Ground) := ¬ ∃ a, r = RatFunc.C a
def off (χ : RatFunc Ground → Fin 4) (D : ℕ) :=
  ∃ r ∈ plane D, nonconstant r ∧ (χ r = χ 0 ∨ χ r = χ 1)

def repeatX (χ : RatFunc Ground → Fin 4) (d : ℕ) :=
  ∃ s : Ground, s ≠ 0 ∧ RatFunc.C s ∈ opSet omegaK d ∧
    χ (RatFunc.X + RatFunc.C s) = χ RatFunc.X

theorem off_exit (h : off χ D) : Exit (plane D) χ 0 1 := by
  obtain ⟨r,m,n,c⟩ := h
  refine ⟨r,m,c,?_⟩
  rintro ⟨a,ha⟩
  exact n ⟨a, by simpa using ha⟩

theorem off_both {s : Ground} (ne : s ≠ 0) (a : Ground) :
    ¬runs (RatFunc.C a) (RatFunc.X-RatFunc.C a) (RatFunc.X+RatFunc.C s) := by
  rintro ⟨c,e⟩
  have f := congrArg (sub (1:Groundˣ) (1:Ground)) e
  simp only [map_add,map_mul,map_sub,sub_var,sub_const,Units.val_one,map_one,one_mul] at f
  have y : RatFunc.C c = (1:RatFunc Ground) := by linear_combination e - f
  rw [y, one_mul,add_sub_cancel] at e
  exact ((map_ne_zero RatFunc.C).mpr ne (add_eq_left.mp e))

theorem X_points (n : ℕ) : (0:RatFunc Ground) ∈ plane n ∧ (1:RatFunc Ground) ∈ plane n ∧
    (RatFunc.X : RatFunc Ground) ∈ plane n := by
  have z : RatFunc.C (0:Ground) ∈ opSet omegaK n := by rw [map_zero]; exact opSet_zero _ _
  have o : RatFunc.C (1:Ground) ∈ opSet omegaK n := by rw [map_one]; exact opSet_one _ _
  exact ⟨Finset.mem_image.mpr ⟨(0,0),(mem_points _).mpr ⟨z,z⟩,by simp [SecondChart.sec,lin]⟩,
    Finset.mem_image.mpr ⟨(0,1),(mem_points _).mpr ⟨z,o⟩,by simp [SecondChart.sec,lin]⟩,
    Finset.mem_image.mpr ⟨(1,0),(mem_points _).mpr ⟨o,z⟩,by simp [SecondChart.sec,lin]⟩⟩

theorem positive (le : d ≤ D) (seen : seen {0,1,RatFunc.X} χ) (a : off χ D)
    (b : repeatX χ d) : Weak (plane D) χ := by
  obtain ⟨s,nz,ms,h⟩ := b
  have q : RatFunc.C (1:Ground) ∈ opSet omegaK D := by rw [map_one]; exact opSet_one _ _
  have r : RatFunc.X + RatFunc.C s ∈ plane D :=
    Finset.mem_image.mpr ⟨(1,s),(mem_points _).mpr ⟨q,opSet_mono _ le ms⟩,
      by simp [SecondChart.sec,lin]⟩
  obtain ⟨z,o,x⟩ := X_points D
  exact ⟨0,1,RatFunc.X,z,o,x,seen,off_exit a,
    ⟨_,r,.inr h,by simpa only [map_zero] using off_both nz 0⟩,
    ⟨_,r,.inr h,by simpa only [map_one] using off_both nz 1⟩⟩

theorem named (seen : seen {0,1,RatFunc.X} χ) :
    ∃ p : Paint, p.val (χ RatFunc.X) = 1 ∧ p.val (χ 0) = 2 ∧ p.val (χ 1) = 3 := by
  have q : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      TriEnergy.tricolor c a b := by decide +kernel
  exact Row.star_repaint _ _ _ (q _ _ _ (SecondChart.seen_three.mp seen))

theorem unpaint {p : Paint} (a : p.val (χ 0) = 2) (b : p.val (χ 1) = 3)
    (n : ¬off χ D) (r : RatFunc Ground) (m : r ∈ plane D) (nc : nonconstant r) :
    p.val (χ r) ≠ 2 ∧ p.val (χ r) ≠ 3 :=
  ⟨fun e => n ⟨_,m,nc,.inl (p.val.injective (e.trans a.symm))⟩,
    fun e => n ⟨_,m,nc,.inr (p.val.injective (e.trans b.symm))⟩⟩

#print axioms off_both
#print axioms positive
#print axioms named
end ConcreteF.Child

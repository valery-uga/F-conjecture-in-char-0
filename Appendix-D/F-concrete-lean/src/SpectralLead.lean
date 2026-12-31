import SpectralWord

/-!
# Relative approximation to a signed leading ratio

The estimate uses the actual functions ratioOne, whichTwo and extra
of the two finite experiments. Its size is fixed before the lifts.
-/

open scoped Classical BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k A U : Type*} [Field k] [Fintype U]
    {p : AbsoluteValue k ℝ} {N M stage n : ℕ} {L : ℕ → ℕ}

def levelValue (u r : kˣ) (M i : ℕ) : kˣ := u * r^(M*i)

def site (m : A → kˣ) (sign r : kˣ) (M : ℕ) (a b c : A) (i j l : Fin (3*N)) :=
  if wins i j l then (1:kˣ) else extra sign r M i j l * ratioOne m (whichTwo i j l) a b c

theorem site_formula (m : A → kˣ) (r : kˣ) (M : ℕ) (a b c : A)
    (i j l : Fin (3*N)) (ne : i ≠ j) :
    (site m (-1) r M a b c i j l).val =
      leadValue (levelValue (m a) r M i.val).val (levelValue (m b) r M j.val).val
        i.val j.val /
      leadValue (levelValue (m a) r M i.val).val (levelValue (m c) r M l.val).val
        i.val l.val := by
  have e : wins i j l ↔ ¬ i < j ∧ ¬ i < l := by unfold wins; omega
  unfold site
  simp only [e,extra,ratioOne,whichTwo,levelValue,leadValue,Fin.lt_def]
  by_cases h : i.val < j.val <;> by_cases t : i.val < l.val
  all_goals simp [h,t,Units.val_inv_eq_inv_val]
  all_goals field_simp

theorem site_trivial (M : ℕ) (a b c : A) (i j l : Fin (3*N)) :
    site (fun _ => (1:kˣ)) 1 1 M a b c i j l = 1 := by
  simp [site,ratioOne,extra]

def siteNeed (U : Type*) [Fintype U] (L : ℕ → ℕ)
    (stage M N n : ℕ) :=
  max (ampNeed U L stage (3*(3*n))) (prodNeed (M*(3*N)) (3*(3*(3*n))))

theorem siteNeed_pos (U : Type*) [Fintype U] (L : ℕ → ℕ)
    (stage M N : ℕ) (hn : 0 < n) : 0 < siteNeed U L stage M N n :=
  lt_of_lt_of_le (prodNeed_pos _ (by omega : 0 < 3*(3*(3*n)))) (le_max_right _ _)

theorem near_ratioOne {m m' : A → kˣ} (hn : 0 < n)
    (h : ∀ a, Near p (3*n) (m a) (m' a)) (s : Fin 3) (a b c : A) :
    Near p n (ratioOne m s a b c) (ratioOne m' s a b c) := by
  unfold ratioOne
  split
  · exact (h c).inv.mul (h b) hn
  split
  · exact (h a).inv.mul (h b) hn
  exact (h c).inv.mul (h a) hn

theorem near_extra {sign sign' r r' : kˣ} (hn : 0 < n)
    (hs : Near p (3*n) sign sign')
    (hr : Near p (prodNeed (M*(3*N)) (3*(3*n))) r r') (i j l : Fin (3*N)) :
    Near p n (extra sign r M i j l) (extra sign' r' M i j l) := by
  have e (u v : Fin (3*N)) :
      Near p (3*n) (r^(M*u.val) * (r^(M*v.val))⁻¹)
        (r'^(M*u.val) * (r'^(M*v.val))⁻¹) :=
    (hr.pow (by omega) _ (Nat.mul_le_mul_left _ u.isLt.le)).mul
      (hr.pow (by omega) _ (Nat.mul_le_mul_left _ v.isLt.le)).inv (by omega)
  unfold extra
  split
  · split
    · exact (e j l).relax hn (by omega)
    exact hs.inv.mul (e j i) hn
  exact hs.mul (e i l) hn

theorem near_site {g h : U → kˣ} (hn : 0 < n)
    (e : ∀ u, Near p (siteNeed U L stage M N n) (g u) (h u))
    (sign r : U) (a b c : Amp U L stage) (i j l : Fin (3*N)) :
    Near p n (site (ampWord g L stage) (g sign) (g r) M a b c i j l)
      (site (ampWord h L stage) (h sign) (h r) M a b c i j l) := by
  have a9 : 0 < 3*(3*n) := by omega
  have ew (v) : Near p (3*(3*n)) (ampWord g L stage v) (ampWord h L stage v) :=
    near_ampWord _ a9 (fun u => (e u).relax (a9.trans_le (ampNeed_ge _ _ _ _))
      (le_max_left _ _)) _
  have signE := (e sign).relax a9
    ((ampNeed_ge U L stage _).trans (le_max_left _ _))
  have radE : Near p (prodNeed (M*(3*N)) (3*(3*(3*n)))) (g r) (h r) :=
    (e r).relax (prodNeed_pos _ (by omega)) (le_max_right _ _)
  unfold site
  split
  · exact Near.self _ _ _
  exact (near_extra (by omega) signE radE i j l).mul
    (near_ratioOne (by omega) ew _ a b c) hn

#print axioms site_formula
#print axioms near_site
end ConcreteF.TriEnergy.Spectral

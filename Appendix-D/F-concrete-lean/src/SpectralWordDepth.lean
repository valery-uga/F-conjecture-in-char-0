import SpectralScale

/-! # Arithmetic depth of the ratios used in the two experiments -/

open scoped Classical BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k U A : Type*} [Field k] [Fintype U] {w : k}
variable {d e m N j : ℕ} {a b : kˣ}

def Budget (w : k) (d : ℕ) (a : kˣ) := RatFunc.C a.val ∈ opSet w d

theorem Budget.mono (ha : Budget w d a) (de : d ≤ e) : Budget w e a :=
  opSet_mono _ de ha

theorem Budget.one (w : k) (d : ℕ) : Budget w d 1 := by
  rw [Budget,Units.val_one,map_one]; exact opSet_one _ _

theorem Budget.inv (ha : Budget w d a) : Budget w (d+1) a⁻¹ := by
  rw [Budget,Units.val_inv_eq_inv_val,map_inv₀]
  exact opSet_inv ha

theorem Budget.mul (ha : Budget w d a) (hb : Budget w d b) :
    Budget w (d+1) (a*b) := by
  rw [Budget,Units.val_mul,map_mul]
  exact opSet_mul ha hb

theorem Budget.pow (ha : Budget w d a) (n : ℕ) : Budget w (d+n) (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Budget.one _ _
  | succ n ih =>
    rw [pow_succ,← Nat.add_assoc]
    exact ih.mul (ha.mono (Nat.le_add_right _ _))

theorem powerWord_depth {g : U → kˣ} (hg : ∀ v, Budget w d (g v)) (a : U → Fin m) :
    Budget w (d+m+Fintype.card U) (powerWord g m a) := by
  rw [← Finset.card_univ]
  exact unit_depth _ _ (fun v => ((hg v).pow (a v).val).mono
    (Nat.add_le_add_left (a v).isLt.le d))

def amplitudeDepth (U : Type*) [Fintype U] (L : ℕ → ℕ) (j d : ℕ) :=
  d + (∑ i ∈ Finset.range j, L i) + j*(Fintype.card U+3)

theorem amplitudeDepth_ge (U : Type*) [Fintype U] (L : ℕ → ℕ) (j d : ℕ) :
    d ≤ amplitudeDepth U L j d := by unfold amplitudeDepth; omega

theorem amplitudeDepth_step (U : Type*) [Fintype U] (L : ℕ → ℕ) (j d : ℕ) :
    amplitudeDepth U L (j+1) d = amplitudeDepth U L j d + L j + Fintype.card U + 3 := by
  unfold amplitudeDepth
  rw [Finset.sum_range_succ,Nat.add_mul,one_mul]
  omega

theorem ampWord_depth {g : U → kˣ} (hg : ∀ v, Budget w d (g v))
    (L : ℕ → ℕ) (j : ℕ) (a : Amp U L j) :
    Budget w (amplitudeDepth U L j d) (ampWord g L j a) := by
  induction j with
  | zero => exact Budget.one _ _
  | succ j ih =>
    let z : ((U → Fin (L j)) × (U → Fin (L j))) × Amp U L j := a
    have ge := amplitudeDepth_ge U L j d
    have t (u : U → Fin (L j)) :
        Budget w (amplitudeDepth U L j d + L j + Fintype.card U) (powerWord g (L j) u) :=
      (powerWord_depth hg _).mono (by omega)
    rw [amplitudeDepth_step]
    exact ((t z.1.1).inv.mul ((t z.1.2).mono (Nat.le_succ _))).mul
      ((ih z.2).mono (by omega))

theorem ratioOne_depth {f : A → kˣ} (hf : ∀ a, Budget w d (f a))
    (s : Fin 3) (a b c : A) :
    Budget w (d+2) (ratioOne f s a b c) := by
  have h (x y : A) := (hf x).inv.mul ((hf y).mono (Nat.le_succ _))
  unfold ratioOne
  split
  · exact h _ _
  split <;> exact h _ _

theorem extra_depth {sign r : kˣ} (hs : Budget w d sign) (hr : Budget w d r)
    (M : ℕ) (a b c : Fin (3*N)) :
    Budget w (d+M*(3*N)+3) (extra sign r M a b c) := by
  have h (i : Fin (3*N)) : Budget w (d+M*(3*N)) (r^(M*i.val)) :=
    (hr.pow _).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ i.isLt.le) _)
  have z (i j : Fin (3*N)) := ((h i).mono (Nat.le_succ _)).mul (h j).inv
  unfold extra
  split
  · split
    · exact (z _ _).mono (Nat.le_succ _)
    exact (hs.inv.mono (by omega)).mul (z _ _)
  exact (hs.mono (by omega)).mul (z _ _)

def leadDepth (S U : Type*) [Fintype S] [Fintype U] (L : ℕ → ℕ)
    (j M N d : ℕ) := amplitudeDepth U L j d + M*(3*N) + 4 + Fintype.card S

variable {J B : Type*} [Fintype J]

theorem lead_depth (rank : J → B → Fin (3*N)) (g : J → U → kˣ)
    (sign r : J → U) (L : ℕ → ℕ) (j M : ℕ) (h : ∀ v u, Budget w d (g v u))
    (a b c : Targets B J (Amp U L j)) :
    Budget w (leadDepth J U L j M N d)
      (lead rank (fun v => ampWord (g v) L j) (fun v => g v (sign v))
        (fun v => g v (r v)) M a b c) := by
  have ge := amplitudeDepth_ge U L j d
  rw [leadDepth,← Finset.card_univ,lead,ratioMany]
  apply unit_depth
  intro v
  split
  · exact Budget.one _ _
  change Budget w (amplitudeDepth U L j d + M*(3*N) + 4) _
  exact ((extra_depth (h v (sign v)) (h v (r v)) M _ _ _).mono (by omega)).mul
    ((ratioOne_depth (ampWord_depth (h v) L j) _ _ _ _).mono (by omega))

#print axioms ampWord_depth
#print axioms lead_depth
end ConcreteF.TriEnergy.Spectral

import ResidualVariance

/-!
# One arithmetic round

The data involve only scalar probability arrays. A principal comparison,
two refinements and an integral-shift comparison each have error at most
4t in the mean dual distance. The list weights may be selected later.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {k G I K : Type} [Field k] [CommGroup G] [Fintype G]
variable {U V Z : Profile G k} {t σ : ℝ}

def scaled (a : kˣ) (U : Profile G k) : Profile G k :=
  fun g => (U g).map (fun x => (a:k)*x)

def Refined (t : ℝ) (U V : Profile G k) : Prop :=
  ∃ s : Law G, Near (4*t) U (smooth s V)

def Local (t : ℝ) (S : Finset kˣ) (U V Z : Profile G k) : Prop :=
  Refined t U V ∧ Refined t Z V ∧
    ∃ d : ↥S → G, (∀ i, Near (4*t) (rotate (d i) U) (scaled i.val U)) ∧
      ∀ i, Near (4*t) Z (rotate (d i) Z)

theorem local_mix {S : Finset kˣ} {q : ↥S → ℝ}
    (hq : IsLaw q) (d : ↥S → G)
    (base : ∀ i, Near (4*t) (rotate (d i) U) (scaled i.val U))
    (shifted : ∀ i, Near (4*t) Z (rotate (d i) Z)) :
    Near (4*t) (smooth (Law.pack q hq d) U)
      (principal (Law.pack q hq Subtype.val) U) ∧
      Near (4*t) Z (smooth (Law.pack q hq d) Z) := by
  constructor
  · exact Near.blend_right (p := fun i => rotate (d i) U)
      (q := fun i => scaled i.val U) base (Law.pack q hq id)
  · have step := Near.blend_right (p := fun _ => Z) (q := fun i => rotate (d i) Z)
      shifted (Law.pack q hq id)
    intro F h
    have r := step F h
    simp only [blendLaw_eval, Law.const] at r
    simp only [smooth_eval]
    exact r

variable [Fintype I] (T : Table k) (m c : I → k)
  {f : Vectors T I} (hf : ∀ i, FiniteVec T (f i))
  (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (size : familySq T w f ≤ 1)

def Small (T : Table k) (w : I → ℝ) (m c : I → k) (f : Vectors T I)
    (σ : ℝ) (S : Finset kˣ) : Prop :=
  ∃ p : ↥S → ℝ, IsLaw p ∧ familySq T w (average T (action m c) p Subtype.val f) ≤ σ

include hf hw size

theorem transfer_step {S : Finset kˣ} (localData : Local t S U V Z)
    (gap : cost T w m c f V ≤ cost T w m c f U + t) (small : Small T w m c f σ S) :
    cost T w m c f Z ≤ σ + 41*t := by
  obtain ⟨⟨s,hs⟩,⟨b,hb⟩,d,hd,hz⟩ := localData
  obtain ⟨q,hq,smallQ⟩ := small
  obtain ⟨hu,hv⟩ := local_mix hq d hd hz
  let a := Law.pack q hq d
  have near := fun {X Y : Profile G k} (h : Near (4*t) X Y) =>
    abs_le.mp (cost_near T m c hf w hw size h)
  have low : cost T w m c f (smooth a U) ≤ σ+8*t := by
    have cmp := (near hu).2
    have mean : cost T w m c f (principal (Law.pack q hq Subtype.val) U) ≤ σ :=
      (cost_principal T m c hf w hw _ _).trans smallQ
    unfold a
    linarith only [cmp,mean]
  have residual :
      cost T w m c f U - cost T w m c f (smooth a U) ≤
      cost T w m c f V - cost T w m c f (smooth a V) + 16*t := by
    linarith only [dissipation T m c hf w hw a s V,(near hs).2,
      (near (hs.smooth_right a)).1]
  have bridge : cost T w m c f (smooth a V) ≤ σ+25*t := by
    linarith only [gap,low,residual]
  have shifted : cost T w m c f (smooth a Z) ≤ σ+33*t := by
    linarith only [bridge, smooth_comm_bound T m c hf w hw a b V,
      (near (hb.smooth_right a)).2]
  linarith only [shifted,(near hv).2]

theorem averaged_transfer [Fintype K] [Nonempty K] (ht : 0 < t) (hσ : 0 ≤ σ)
    (count : 2 ≤ (Fintype.card K:ℝ)*t)
    (gap : cost T w m c f V ≤ cost T w m c f U + t)
    (S : K → Finset kˣ) (small : ∀ i, Small T w m c f σ (S i))
    (Z : K → Profile G k) (few : ∃ exc : Finset K, exc.card ≤ 2 ∧
      ∀ i, i ∉ exc → Local t (S i) U V (Z i)) :
    cost T w m c f (blendLaw (Law.uniform K) Z) ≤ σ + 42*t := by
  obtain ⟨exc,he,hgood⟩ := few
  have pt (i : K) :
      cost T w m c f (Z i) ≤ σ+41*t+flag (i ∈ exc) := by
    by_cases e : i ∈ exc
    · rw [flag_true e]
      exact ((cost_le T m c hf w hw _).trans size).trans (le_add_of_nonneg_left (by positivity))
    rw [flag_false e,add_zero]
    exact transfer_step T m c hf w hw size (hgood i e) gap (small _)
  have exceptional : (𝔼 i : K, flag (i ∈ exc)) ≤ t := by
    change prob (fun i => i ∈ exc) ≤ t
    rw [prob_card, div_le_iff₀ (by positivity),mul_comm]
    apply le_trans _ count
    norm_cast
    have card (p : K → Prop) [DecidablePred p] (imp : ∀ x, p x → x ∈ exc) :
        (Finset.univ.filter p).card ≤ 2 :=
      (Finset.card_le_card (fun x hx => imp x (Finset.mem_filter.mp hx).2)).trans he
    exact @card (fun x => x ∈ exc) (fun x => Classical.propDecidable _) (fun _ h => h)
  apply (cost_blend T m c hf w hw (Law.uniform K) Z).trans
  rw [Law.uniform_eval]
  apply (expect_mono pt).trans
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  linarith

omit hf hw size in
theorem telescope {R : ℕ} (Q : ℕ → ℝ) (more : 1 < (R:ℝ)*t)
    (nn : 0 ≤ Q 0) (bound : Q R ≤ 1) :
    ∃ j < R, Q (j+1) ≤ Q j + t := by
  by_contra! none
  have acc (n : ℕ) (hn : n ≤ R) : n*t ≤ Q n := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul] using nn
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add (ih (by omega)) le_rfl).trans (none _ hn).le
  exact more.not_ge ((acc R le_rfl).trans bound)

#print axioms transfer_step
#print axioms averaged_transfer
#print axioms telescope
end ConcreteF.TriEnergy.Residual

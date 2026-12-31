import RayPatternWord

/-!
# The reciprocal direction estimate (7)

Use any sampler Q on a finite nonempty index type V, including a translate
of V and a translate of its negative.  A single-letter additive comparison
is sufficient. The product law on start vertices and Y is independent of
the choice of the word.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
noncomputable section
namespace ConcreteF.RayPattern
variable {k V : Type*} [Field k] [Fintype V] {n : ℕ}
  {χ : RatFunc k → Fin 4} {w h c d₀ : k} {d : ℕ}
  {S : Finset (RatFunc k)} {Y Z : Law k} {η ε κ : ℝ}
  {E : Finset (k×k)} {I Xi : Finset k}

/-- The two comparisons and membership conditions for the sums in the word test. -/
structure WordTests (Q : V → k) (E : Finset (k×k)) (n : ℕ) (d₀ : k)
    (Y : Law k) (Xi : Finset k) (κ ε : ℝ) : Prop where
  boundary : ∀ v : Letters E n, ∀ P : k → Prop, prob (fun s => P (Q s)) ≤
    prob (fun s => P (Q s + shift A v)) + κ/2
  moves : ∀ v : Letters E n, Trans Y ε (-(shift B v/d₀))
  inXi : ∀ v : Letters E n, ∀ r ∈ Y.support, amp r d₀ v ≠ 0 → amp r d₀ v ∈ Xi

theorem wordTests_of_letters {Q : V → k} {e : ℝ}
    (en : 0 ≤ e) (small : n*e ≤ κ/2)
    (moves : ∀ v : Letters E n, Trans Y ε (-(shift B v/d₀)))
    (xi : ∀ v : Letters E n, ∀ r ∈ Y.support, amp r d₀ v ≠ 0 → amp r d₀ v ∈ Xi)
    (letters : ∀ pair ∈ E, ∀ P : k → Prop, prob (fun s => P (Q s)) ≤
      prob (fun s => P (Q s + inc pair 1)) + e) :
    WordTests Q E n d₀ Y Xi κ ε := by
  refine ⟨?_,moves,xi⟩
  have one (a : Alpha E) (P : k → Prop) : prob (fun s => P (Q s)) ≤
      prob (fun s => P (Q s + A a)) + e := by
    rcases a with _ | (_ | pair)
    · simpa only [A,add_zero] using le_add_of_nonneg_right (a := prob (fun s => P (Q s))) en
    · simpa only [A,add_zero] using le_add_of_nonneg_right (a := prob (fun s => P (Q s))) en
    · simpa only [A,inc,one_mul] using letters pair.val pair.property P
  intro v P
  have bound (s : Finset (Fin n)) :
      prob (fun u => P (Q u)) ≤ prob (fun u => P (Q u + ∑ j ∈ s, A (v j))) +
        s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have new := one (v i) (fun x => P (x + ∑ j ∈ s, A (v j)))
      simp only [add_assoc] at new
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [ih,new]
  exact le_trans (bound Finset.univ) (add_le_add le_rfl (by simpa using small :
     (Finset.univ : Finset (Fin n)).card*(e : ℝ) ≤ κ/2))

theorem word_prob {Q : V → k}
    (T : WordTests Q E n d₀ Y Xi κ ε)
    (en : 0 ≤ ε) (small : ε < η)
    (many : κ ≤ prob (fun u => Eligible χ h c Y Z η I (-(Q u)/d₀)))
    (v : Letters E n) :
    (3*η-ε)*(κ/2) ≤ 𝔼 u, Y.avg (fun r =>
        flag (Live χ h c Y Z η I Xi (idx (Q u) d₀ v) (amp r d₀ v))) := by
  let ok := Eligible χ h c Y Z η I
  have moved := T.boundary v (fun s => ok (-s/d₀))
  have many' : κ/2 ≤ prob (fun u => ok (idx (Q u) d₀ v)) := by
    change κ ≤ prob (fun u => ok (-(Q u)/d₀)) at many
    unfold idx
    linarith only [many,moved]
  refine le_trans (mul_le_mul_of_nonneg_left many' (by linarith : 0 ≤ 3*η-ε)) ?_
  unfold prob
  rw [Finset.mul_expect]
  apply expect_mono
  intro u
  let i := idx (Q u) d₀ v
  by_cases el : ok i
  · rw [flag_true el,mul_one]
    have st := (abs_le.mp (T.moves v (fun s => flag (hits χ h c i s))
      (fun _ => (abs_of_nonneg (flag_nn _)).trans_le (flag_le _)))).1
    have lower : 3*η ≤ Y.avg (fun s => flag (hits χ h c i s)) := el.2.2.1
    have e : 3*η-ε ≤ Y.avg (fun r => flag (hits χ h c i (amp r d₀ v))) := by
      unfold amp
      simp only [sub_eq_add_neg]
      linarith only [st,lower]
    apply e.trans
    refine Y.avg_mono (fun r hr => flag_mono (fun success =>
      ⟨el,T.inXi v r hr success.1,success⟩))
  rw [flag_false el,mul_zero]
  exact Y.avg_nonneg fun _ _ => flag_nn _

variable [Nonempty V]

theorem direction [CharZero k] (Q : V → k)
    (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (tests : WordTests Q E n d₀ Y Xi κ ε)
    (dn : d₀ ≠ 0) (en : 0 ≤ ε) (small : ε < η) (kp : 0 < κ)
    (dhj : DenseLine (Alpha E) n (κ*η)) :
    prob (fun u => Eligible χ h c Y Z η I (-(Q u)/d₀)) < κ := by
  by_contra! many
  let P := fun (v : Letters E n) (u : V) (r : k) =>
    flag (Live χ h c Y Z η I Xi (idx (Q u) d₀ v) (amp r d₀ v))
  have perWord (v : Letters E n) : (3*η-ε)*(κ/2) ≤ 𝔼 u, Y.avg (P v u) :=
    word_prob tests en small many v
  have upper (u : V) : (𝔼 v, Y.avg (P v u)) ≤ κ*η := by
    unfold Law.avg
    rw [← wgt_expect Y.p (fun r v => P v u r.val)]
    apply Y.law.le
    intro r
    exact (no_dense T ray en small.le dhj (Q u) r.val d₀ dn (Y := Y)).le
  have lo : (3*η-ε)*(κ/2) ≤ 𝔼 v : Letters E n, 𝔼 u, Y.avg (P v u) :=
    Finset.le_expect Finset.univ_nonempty (fun v _ => perWord v)
  rw [expect_swap] at lo
  have hi := lo.trans (Finset.expect_le Finset.univ_nonempty (fun u _ => upper u))
  nlinarith only [hi,mul_pos (sub_pos.mpr small) kp]

theorem direction_card [CharZero k] (Q : V → k)
    (T : TestsAt S χ w d h c Z ε E I Xi)
    (ray : OneRay χ h c Z η E)
    (tests : WordTests Q E n d₀ Y Xi κ ε)
    (dn : d₀ ≠ 0) (en : 0 ≤ ε) (small : ε < η) (kp : 0 < κ)
    (dhj : DenseLine (Alpha E) n (κ*η)) :
    ((Finset.univ.filter (fun u => Eligible χ h c Y Z η I (-(Q u)/d₀))).card : ℝ) <
      κ*Fintype.card V := by
  have g := direction Q T ray tests dn en small kp dhj
  rw [prob_card] at g
  exact (div_lt_iff₀ (by positivity : 0 < (Fintype.card V : ℝ))).mp g

#print axioms wordTests_of_letters
#print axioms direction_card
end ConcreteF.RayPattern

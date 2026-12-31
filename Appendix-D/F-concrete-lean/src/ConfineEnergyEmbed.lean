import ConfineEnergy
import VecTreeRows

/-!
# Embedding the point-dilation action into the row action

These are actions on the position variable, by left multiplication on
the whole permutation group. Choose a representative in each orbit.
Encode it by a permutation fixing one, so that the remaining scalar can
be recovered by evaluating the new permutation at one. This argument
is only for norm comparisons. No height tests use the encoded points.
-/
open scoped Classical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree ConcreteF.TwoCenter
noncomputable section
namespace ConcreteF.Confine

variable {k : Type*} [Field k]

theorem hom_inj (x : RatFunc k) : Function.Injective (dilHom x) := by
  intro r s e
  have h := congrArg (fun p : Posn k => p (1+x)) e
  simp only [dilHom_apply,dilation_apply,add_sub_cancel_right,mul_one] at h
  exact Units.ext (RatFunc.C_injective (add_left_cancel h))

theorem row_one (r : kˣ) : rowOp 0 0 r (1:RatFunc k) = RatFunc.C (r:k) := by
  simp [rowOp,rowMap]

def orbit (x : RatFunc k) (g : Posn k) := Set.range (fun r : kˣ => dilHom x r*g)

theorem orbit_mem (x : RatFunc k) (g : Posn k) : g ∈ orbit x g :=
  ⟨1,by dsimp only; rw [map_one,one_mul]⟩

def rep (x : RatFunc k) (g : Posn k) : Posn k :=
  (show (orbit x g).Nonempty from ⟨g,orbit_mem x g⟩).some

theorem rep_eq (x : RatFunc k) (g : Posn k) (r : kˣ) :
    rep x (dilHom x r*g) = rep x g := by
  have h : orbit x (dilHom x r*g) = orbit x g := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a*r,by dsimp only; rw [map_mul,mul_assoc]⟩
    rintro ⟨a,rfl⟩
    exact ⟨a*r⁻¹,by dsimp only; rw [← mul_assoc,← map_mul,inv_mul_cancel_right]⟩
  unfold rep
  congr 1

theorem exists_factor (x : RatFunc k) (g : Posn k) :
    ∃ r : kˣ, dilHom x r * rep x g = g := by
  have h : rep x g ∈ orbit x g :=
    (show (orbit x g).Nonempty from ⟨g,orbit_mem x g⟩).some_mem
  obtain ⟨a,ha⟩ := h
  refine ⟨a⁻¹,?_⟩
  rw [← ha,map_inv,inv_mul_cancel_left]

def factor (x : RatFunc k) (g : Posn k) := Classical.choose (exists_factor x g)

theorem factor_spec (x : RatFunc k) (g : Posn k) : dilHom x (factor x g)*rep x g = g :=
  Classical.choose_spec (exists_factor x g)

theorem factor_mul (x : RatFunc k) (g : Posn k) (r : kˣ) :
    factor x (dilHom x r*g) = r*factor x g := by
  apply hom_inj x
  apply mul_right_cancel (b := rep x g)
  have f := factor_spec x (dilHom x r*g)
  rw [rep_eq] at f
  rw [map_mul,mul_assoc,factor_spec,f]

variable [CharZero k]

theorem coding (k : Type*) [Field k] [CharZero k] :
    ∃ e : Posn k → Posn k, Function.Injective e ∧ ∀ g, e g 1 = 1 := by
  let s : Set (RatFunc k) := {1}
  have lt : Cardinal.mk ↥s < Cardinal.mk (RatFunc k) := by
    rw [show s = {1} from rfl,Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk _)
  obtain ⟨b⟩ := Cardinal.eq.mp (Cardinal.mk_compl_of_infinite s lt).symm
  refine ⟨fun g => g.extendDomain b,?_,fun g => g.extendDomain_apply_not_subtype b
    (show (1:RatFunc k) ∉ sᶜ by simp [s])⟩
  intro g h eq
  dsimp only at eq
  ext1 z
  apply b.injective
  apply Subtype.ext
  rw [← g.extendDomain_apply_image b,← h.extendDomain_apply_image b,eq]

structure Embedding (x : RatFunc k) where
  map : Posn k → Posn k
  inj : Function.Injective map
  equiv : ∀ r g, map (dilHom x r*g) = rowHom 0 0 r * map g

theorem embedding (x : RatFunc k) : Nonempty (Embedding x) := by
  obtain ⟨e,inj,fix⟩ := coding k
  let m := fun g => rowHom 0 0 (factor x g) * e (rep x g)
  refine ⟨m,?_,?_⟩
  · intro g h eq
    have c := congrArg (fun p : Posn k => p 1) eq
    simp only [m,Equiv.Perm.mul_apply,fix] at c
    change rowOp 0 0 (factor x g) 1 = rowOp 0 0 (factor x h) 1 at c
    rw [row_one,row_one] at c
    have a : factor x g = factor x h := Units.ext (RatFunc.C_injective c)
    unfold m at eq
    rw [a] at eq
    have t := inj (mul_left_cancel eq)
    exact (factor_spec x g).symm.trans (by rw [a,t,factor_spec])
  intro r g
  unfold m
  rw [rep_eq,factor_mul,map_mul,mul_assoc]

#print axioms embedding
end ConcreteF.Confine

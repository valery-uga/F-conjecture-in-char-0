import StarsCert

/-!
# A positive side certificate gives the transverse pairs

In a fixed triangle, require one point off each side with the color
of either endpoint. The next test may use any direction, chosen after
the finite list. Only two points per pair of active colors are needed.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Physical

variable {k : Type*} [Field k] {χ : RatFunc k → Fin 4}
    {B D : Finset (RatFunc k)} {x y z h : RatFunc k}

def Exit (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (x y : RatFunc k) :=
  ∃ r ∈ B, (χ r = χ x ∨ χ r = χ y) ∧ ¬runs x (y-x) r

def SideCert (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (x y z : RatFunc k) :=
  x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ seen {x,y,z} χ ∧
  Exit B χ x y ∧ Exit B χ x z ∧ Exit B χ y z

def Weak (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) :=
  ∃ x y z, SideCert B χ x y z

def Pair (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (h : RatFunc k) (c d : Fin 4) :=
  ∃ x ∈ B, ∃ y ∈ B, χ x = c ∧ χ y = d ∧ ¬runs x h y

def Spread (B : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) (h : RatFunc k) :=
  Pair B χ h 2 3 ∧ Pair B χ h 1 3 ∧ Pair B χ h 1 2

theorem Exit.mono (q : Exit B χ x y) (sub : B ⊆ D) : Exit D χ x y := by
  obtain ⟨u,hu,paint,off⟩ := q
  exact ⟨u,sub hu,paint,off⟩

theorem Exit.symm (q : Exit B χ x y) (ne : x ≠ y) : Exit B χ y x := by
  obtain ⟨r,hr,paint,off⟩ := q
  exact ⟨r,hr,paint.symm,fun hz => off ((same_run (last_runs x y)
    (base_runs x (y-x)) ne.symm r).mpr hz)⟩

theorem Exit.pair (q : Exit B χ x y) (hx : x ∈ B) (hy : y ∈ B)
    (ne : χ x ≠ χ y) (h : RatFunc k) : Pair B χ h (χ x) (χ y) := by
  by_cases p : runs x h y
  · obtain ⟨r,hr,paint,off⟩ := q
    have noth : ¬ runs x h r :=
      fun t => off ((same_run (base_runs x h) p (fun e => ne (congrArg χ e)) r).mp t)
    rcases paint with hx'|hy'
    · exact ⟨r,hr,y,hy,hx',rfl,fun a => noth (p.trans a.symm)⟩
    exact ⟨x,hx,r,hr,rfl,hy',noth⟩
  exact ⟨x,hx,y,hy,rfl,rfl,p⟩

theorem Pair.flip {c d : Fin 4} (q : Pair B χ h c d) : Pair B χ h d c := by
  obtain ⟨r,hr,s,hs,a,b,t⟩ := q
  exact ⟨s,hs,r,hr,b,a,fun p => t p.symm⟩

theorem Pair.mono {c d : Fin 4} (p : Pair B χ h c d) (sub : B ⊆ D) :
    Pair D χ h c d := by
  obtain ⟨a,ha,b,hb,q⟩ := p
  exact ⟨a,sub ha,b,sub hb,q⟩

theorem Weak.mono (w : Weak B χ) (sub : B ⊆ D) : Weak D χ := by
  obtain ⟨x,y,z,hx,hy,hz,a,b,c,e⟩ := w
  exact ⟨x,y,z,sub hx,sub hy,sub hz,a,b.mono sub,c.mono sub,e.mono sub⟩

private theorem perm {Q : Fin 4 → Fin 4 → Prop} {a b c : Fin 4}
    (sym : ∀ i j, Q i j → Q j i)
    (seen : ({a,b,c} : Finset (Fin 4)) = {1,2,3})
    (ab : Q a b) (ac : Q a c) (bc : Q b c) :
    Q 2 3 ∧ Q 1 3 ∧ Q 1 2 := by
  have cases : ∀ i j l : Fin 4, ({i,j,l} : Finset (Fin 4)) = {1,2,3} →
      (i=1 ∧ j=2 ∧ l=3) ∨ (i=1 ∧ j=3 ∧ l=2) ∨
      (i=2 ∧ j=1 ∧ l=3) ∨ (i=2 ∧ j=3 ∧ l=1) ∨
      (i=3 ∧ j=1 ∧ l=2) ∨ (i=3 ∧ j=2 ∧ l=1) := by decide +kernel
  have ba := sym _ _ ab
  have ca := sym _ _ ac
  have cb := sym _ _ bc
  rcases cases _ _ _ seen with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by assumption⟩

theorem SideCert.spread (a : SideCert B χ x y z) (h : RatFunc k) : Spread B χ h := by
  obtain ⟨hx,hy,hz,hit,exy,exz,eyz⟩ := a
  have names := SecondChart.seen_three.mp hit
  have distinct : ∀ i j l : Fin 4, ({i,j,l} : Finset (Fin 4)) = {1,2,3} →
      i ≠ j ∧ i ≠ l ∧ j ≠ l := by decide +kernel
  obtain ⟨ab,ac,bc⟩ := distinct _ _ _ names
  exact perm (Q := Pair B χ h) (fun _ _ => Pair.flip) names
    (exy.pair hx hy ab h) (exz.pair hx hz ac h) (eyz.pair hy hz bc h)

theorem Weak.spread (a : Weak B χ) (h : RatFunc k) : Spread B χ h := by
  obtain ⟨x,y,z,cert⟩ := a
  exact cert.spread h

#print axioms Exit.pair
#print axioms Weak.spread
end ConcreteF.Physical

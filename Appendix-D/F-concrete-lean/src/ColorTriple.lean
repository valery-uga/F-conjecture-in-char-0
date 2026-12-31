import ColorTiming

/-! An active point occurs in an ordered triangle from the same plane. -/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
open ConcreteF.LinearChild
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p : ℕ} {B : Finset (Pt Ground)} {χ : RatFunc Ground → Fin 4}
    {S : Finset (RatFunc Ground)} {x y z : Pt Ground}

theorem no_row (inc : B.image sec ⊆ S) (line : LinesOn S χ) (c : Colored B χ x y z)
    (xy : x.1 = y.1) (xz : x.1 = z.1) : False := by
  obtain ⟨u,hu⟩ := Two.horizontal_of_slope xy
  obtain ⟨v,hv⟩ := Two.horizontal_of_slope xz
  have m (w) (h : w ∈ B) := inc (Finset.mem_image_of_mem sec h)
  apply line (sec x) 1 0 u v
  · simpa using m x c.mx
  · rw [←hu]; exact m y c.my
  · rw [←hv]; exact m z c.mz
  · simpa using c.cx
  · rw [←hu]; exact c.cy
  · rw [←hv]; exact c.cz

theorem others (cert : Cert (B.image sec) χ) (b c : Fin 4) (hb : b ≠ 0) (hc : c ≠ 0)
    (bad : ∀ y ∈ B, χ (sec y) = b → ∀ z ∈ B, χ (sec z) = c →
       x.1 = y.1 → x.1 = z.1 → False) :
    ∃ y ∈ B, χ (sec y) = b ∧ ∃ z ∈ B, χ (sec z) = c ∧
      x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
  have off (w : Pt Ground) (i : Fin 4) (hi : i ≠ 0) :
      ∃ a ∈ B, χ (sec a) = i ∧ w.1 ≠ a.1 := by
    obtain ⟨a,ha,h,n⟩ := cert_off cert i hi (sec w) 1
    exact ⟨a,ha,h,fun eq => n (Two.horizontal_of_slope eq)⟩
  obtain ⟨y,hy,cy,xy⟩ := off x b hb
  obtain ⟨z,hz,cz,xz⟩ := off x c hc
  by_cases eq : y.1 = z.1
  · obtain ⟨u,hu,cu,yu⟩ := off y b hb
    obtain ⟨v,hv,cv,zv⟩ := off z c hc
    by_cases xu : x.1 = u.1
    · exact ⟨y,hy,cy,v,hv,cv,xy,fun h => bad u hu cu v hv cv xu h,eq ▸ zv⟩
    exact ⟨u,hu,cu,z,hz,cz,xu,xz,fun e => yu (eq.trans e.symm)⟩
  exact ⟨y,hy,cy,z,hz,cz,xy,xz,eq⟩

theorem through (cert : Cert (B.image sec) χ) (inc : B.image sec ⊆ S)
    (line : LinesOn S χ) (hx : x ∈ B) (nz : χ (sec x) ≠ 0) :
    ∃ a b c, Colored B χ a b c ∧ Good a b c ∧ (x = a ∨ x = b ∨ x = c) := by
  rcases (show χ (sec x) = 1 ∨ χ (sec x) = 2 ∨ χ (sec x) = 3 by
    revert nz; generalize χ (sec x) = i; revert i; decide) with h|h|h
  · obtain ⟨y,hy,cy,z,hz,cz,xy,xz,yz⟩ := others (x:=x) cert 2 3 (by decide) (by decide)
      (fun y my ey z mz ez => no_row inc line ⟨hx,my,mz,h,ey,ez⟩)
    have a : Colored B χ x y z := ⟨hx,hy,hz,h,cy,cz⟩
    exact ⟨x,y,z,a,a.good inc line xy xz yz,.inl rfl⟩
  · obtain ⟨y,hy,cy,z,hz,cz,xy,xz,yz⟩ := others (x:=x) cert 1 3 (by decide) (by decide)
      (fun y my ey z mz ez u v => no_row inc line ⟨my,hx,mz,ey,h,ez⟩ u.symm (u.symm.trans v))
    have a : Colored B χ y x z := ⟨hy,hx,hz,cy,h,cz⟩
    exact ⟨y,x,z,a,a.good inc line xy.symm yz xz,.inr (.inl rfl)⟩
  obtain ⟨y,hy,cy,z,hz,cz,xy,xz,yz⟩ := others (x:=x) cert 1 2 (by decide) (by decide)
    (fun y my ey z mz ez u v => no_row inc line ⟨my,mz,hx,ey,ez,h⟩ (u.symm.trans v) u.symm)
  have a : Colored B χ y z x := ⟨hy,hz,hx,cy,cz,h⟩
  exact ⟨y,z,x,a,a.good inc line yz xy.symm xz.symm,.inr (.inr rfl)⟩

#print axioms through
end ConcreteF.Windows.Colors

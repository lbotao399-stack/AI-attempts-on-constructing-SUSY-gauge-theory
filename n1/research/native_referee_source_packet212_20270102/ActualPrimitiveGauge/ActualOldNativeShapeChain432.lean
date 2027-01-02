import ActualOldNativeFixedCountableShape432
namespace Step17Source.Occupied.Marked
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}
def ActualOldNativeShapeChain432 {A B C:ActualCountableColorPath I J Read}
    (hAB:ActualOldNativeFixedCountableShape432 A B)(hBC:ActualOldNativeFixedCountableShape432 B C)
    (hAC:ActualOldNativeFixedCountableShape432 A C):Prop:=
  ∀i j p,hAC.shape i j p=hBC.shape i j (hAB.shape i j p)
namespace ActualOldNativeShapeChain432
theorem refl(A:ActualCountableColorPath I J Read):
    ActualOldNativeShapeChain432 (ActualOldNativeFixedCountableShape432.refl A)
      (ActualOldNativeFixedCountableShape432.refl A) (ActualOldNativeFixedCountableShape432.refl A):=by intro i j p;rfl
theorem mul
    {A₀ A₁ A₂:ActualCountableColorPath I J Read}{B₀ B₁ B₂:ActualCountableColorPath J K Read}
    {a01:ActualOldNativeFixedCountableShape432 A₀ A₁}{a12:ActualOldNativeFixedCountableShape432 A₁ A₂}{a02:ActualOldNativeFixedCountableShape432 A₀ A₂}
    {b01:ActualOldNativeFixedCountableShape432 B₀ B₁}{b12:ActualOldNativeFixedCountableShape432 B₁ B₂}{b02:ActualOldNativeFixedCountableShape432 B₀ B₂}
    (ha:ActualOldNativeShapeChain432 a01 a12 a02)(hb:ActualOldNativeShapeChain432 b01 b12 b02):
    ActualOldNativeShapeChain432 (a01.mul b01) (a12.mul b12) (a02.mul b02):=by
  rintro i k ⟨j,p,q⟩
  change (⟨j,a02.shape i j p,b02.shape j k q⟩:(A₂.mul B₂).Path i k)=
    ⟨j,a12.shape i j (a01.shape i j p),b12.shape j k (b01.shape j k q)⟩
  rw [ha,hb]
theorem add
    {A₀ A₁ A₂ B₀ B₁ B₂:ActualCountableColorPath I J Read}
    {a01:ActualOldNativeFixedCountableShape432 A₀ A₁}{a12:ActualOldNativeFixedCountableShape432 A₁ A₂}{a02:ActualOldNativeFixedCountableShape432 A₀ A₂}
    {b01:ActualOldNativeFixedCountableShape432 B₀ B₁}{b12:ActualOldNativeFixedCountableShape432 B₁ B₂}{b02:ActualOldNativeFixedCountableShape432 B₀ B₂}
    (ha:ActualOldNativeShapeChain432 a01 a12 a02)(hb:ActualOldNativeShapeChain432 b01 b12 b02):
    ActualOldNativeShapeChain432 (a01.add b01) (a12.add b12) (a02.add b02):=by
  intro i j p
  cases p with
  | inl p=>change Sum.inl (a02.shape i j p)=Sum.inl (a12.shape i j (a01.shape i j p));rw [ha]
  | inr p=>change Sum.inr (b02.shape i j p)=Sum.inr (b12.shape i j (b01.shape i j p));rw [hb]
theorem scale
    {A B C:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}{hAC:ActualOldNativeFixedCountableShape432 A C}
    (h:ActualOldNativeShapeChain432 hAB hBC hAC)(a b c:ℂ):
    ActualOldNativeShapeChain432 (hAB.scale a b) (hBC.scale b c) (hAC.scale a c):=h
theorem adj
    {A B C:ActualCountableColorPath I J Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}{hAC:ActualOldNativeFixedCountableShape432 A C}
    (h:ActualOldNativeShapeChain432 hAB hBC hAC):
    ActualOldNativeShapeChain432 hAB.adj hBC.adj hAC.adj:=fun j i p=>h i j p
theorem pow [DecidableEq I]
    {A B C:ActualCountableColorPath I I Read}
    {hAB:ActualOldNativeFixedCountableShape432 A B}{hBC:ActualOldNativeFixedCountableShape432 B C}{hAC:ActualOldNativeFixedCountableShape432 A C}
    (h:ActualOldNativeShapeChain432 hAB hBC hAC):
    ∀k,ActualOldNativeShapeChain432 (hAB.pow k) (hBC.pow k) (hAC.pow k)
  | 0=>refl _
  | k+1=>h.mul (pow h k)
theorem series(a b c:ℕ→ℂ)
    {A B C:ℕ→ActualCountableColorPath I J Read}
    {hAB:∀k,ActualOldNativeFixedCountableShape432 (A k) (B k)}
    {hBC:∀k,ActualOldNativeFixedCountableShape432 (B k) (C k)}
    {hAC:∀k,ActualOldNativeFixedCountableShape432 (A k) (C k)}
    (h:∀k,ActualOldNativeShapeChain432 (hAB k) (hBC k) (hAC k)):
    ActualOldNativeShapeChain432
      (ActualOldNativeFixedCountableShape432.series a b hAB)
      (ActualOldNativeFixedCountableShape432.series b c hBC)
      (ActualOldNativeFixedCountableShape432.series a c hAC):=by
  rintro i j ⟨k,p⟩
  change (⟨k,(hAC k).shape i j p⟩:(ActualCountableColorPath.series c C).Path i j)=
    ⟨k,(hBC k).shape i j ((hAB k).shape i j p)⟩
  rw [h k]
end ActualOldNativeShapeChain432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeShapeChain432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldNativeShapeChain432.series

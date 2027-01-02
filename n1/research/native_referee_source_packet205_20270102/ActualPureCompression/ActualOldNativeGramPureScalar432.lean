import ActualOldNativeFirstPathShapes432
import ActualOldNativePureScalarAdj432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativePureMixedFrame432 (g:ActualOldNativeSpinSite432 n→SU2)(f:ActualOldNativeSpinSite432 m→SU2)
    (i:ActualOldNativeSpinCompression432 n m):SU2 :=
  match i with
  | .inl p=>g p.val
  | .inr q=>f q.val
theorem actualOldNativeAFPureScalar432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativePureScalarShape432 hS g f)(z:ℂ):
    ActualOldNativePureScalarShape432 (actualOldNativeAFShape432 hS z z) (actualOldNativePureMixedFrame432 g f) g :=by
  intro i j p
  cases i with
  | inl i=>
    by_cases h:i.val=j
    · refine ⟨1,?_,?_⟩
      · change (if i.val=j then (1:Mat3) else 0)=_
        simp [actualOldNativePureMixedFrame432,h,adjoint_one]
      · change (if i.val=j then (1:Mat3) else 0)=_
        simp [h]
    · exact ⟨0,by change (if i.val=j then (1:Mat3) else 0)=_;simp [h],
        by change (if i.val=j then (1:Mat3) else 0)=_;simp [h]⟩
  | inr i=>
    obtain ⟨a,h1,h2⟩:=hs.adj i.val j p
    refine ⟨Complex.exp (z/2)*a,?_,?_⟩
    · change Complex.exp (z/2) • S.adj.coeff i.val j p=_
      rw [h1,smul_smul]
      rfl
    · change Complex.exp (z/2) • S'.adj.coeff i.val j ((hS.adj).shape i.val j p)=_
      rw [h2,smul_smul]
theorem actualOldNativeAGPureScalar432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativePureScalarShape432 hS g f)(z:ℂ):
    ActualOldNativePureScalarShape432 (actualOldNativeAGShape432 hS z z) (actualOldNativePureMixedFrame432 g f) f :=by
  intro i j p
  cases i with
  | inl i=>
    obtain ⟨a,h1,h2⟩:=hs i.val j p
    refine ⟨Complex.exp (z/2)*a,?_,?_⟩
    · change Complex.exp (z/2) • S.coeff i.val j p=_
      rw [h1,smul_smul]
      rfl
    · change Complex.exp (z/2) • S'.coeff i.val j (hS.shape i.val j p)=_
      rw [h2,smul_smul]
  | inr i=>
    by_cases h:i.val=j
    · refine ⟨1,?_,?_⟩
      · change (if i.val=j then (1:Mat3) else 0)=_
        simp [actualOldNativePureMixedFrame432,h,adjoint_one]
      · change (if i.val=j then (1:Mat3) else 0)=_
        simp [h]
    · exact ⟨0,by change (if i.val=j then (1:Mat3) else 0)=_;simp [h],
        by change (if i.val=j then (1:Mat3) else 0)=_;simp [h]⟩

theorem actualOldNativeGramPureScalar432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}{hP:ActualOldNativeFixedCountableShape432 P P'}
    {hB:ActualOldNativeFixedCountableShape432 B B'}{hH:ActualOldNativeFixedCountableShape432 H H'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativePureScalarShape432 hS g f)(hp:ActualOldNativePureScalarShape432 hP g g)
    (hb:ActualOldNativePureScalarShape432 hB g g)(hh:ActualOldNativePureScalarShape432 hH f f)(z:ℂ):
    ActualOldNativePureScalarShape432 (actualOldNativeGramShape432 hS hP hB hH z z)
      (actualOldNativePureMixedFrame432 g f) (actualOldNativePureMixedFrame432 g f) :=by
  exact ((((actualOldNativeAFPureScalar432 hs z).mul hb).mul hp).mul
    ((actualOldNativeAFPureScalar432 hs (star z)).mul hb).adj).add
      (((actualOldNativeAGPureScalar432 hs z).mul
        ((ActualOldNativePureScalarShape432.one f).add (hh.scale (-1)))).mul (actualOldNativeAGPureScalar432 hs (star z)).adj)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGramPureScalar432

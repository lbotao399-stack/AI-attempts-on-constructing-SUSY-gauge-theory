import ActualOldNativeGaugeShape432
import ActualOldNativeFirstPathShapes432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativeMixedGaugeFrame432(g:ActualOldNativeSpinSite432 n→SU2)(f:ActualOldNativeSpinSite432 m→SU2)
    (i:ActualOldNativeSpinCompression432 n m):SU2:=
  match i with
  | .inl p=>g p.val
  | .inr q=>f q.val

theorem actualOldNativeAFGaugeShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativeGaugeShape432 hS g f)(z:ℂ):
    ActualOldNativeGaugeShape432 (actualOldNativeAFShape432 hS z z) (actualOldNativeMixedGaugeFrame432 g f) g:=by
  intro i j p
  cases i with
  | inl i=>
    change (if i.val=j then (1:Mat3) else 0)=adMatrix (g i.val)*(if i.val=j then (1:Mat3) else 0)*adMatrix ((g j)⁻¹)
    by_cases h:i.val=j
    · simp only [h,if_true]
      rw [mul_one,←adjoint_mul,mul_inv_cancel,adjoint_one]
    · simp only [h,if_false,mul_zero,zero_mul]
  | inr i=>
    change Complex.exp (z/2) • S.adj.coeff i.val j p=
      adMatrix (f i.val)*(Complex.exp (z/2) • S'.adj.coeff i.val j ((hS.adj).shape i.val j p))*adMatrix ((g j)⁻¹)
    rw [hs.adj,mul_smul_comm,smul_mul_assoc]
theorem actualOldNativeAGGaugeShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativeGaugeShape432 hS g f)(z:ℂ):
    ActualOldNativeGaugeShape432 (actualOldNativeAGShape432 hS z z) (actualOldNativeMixedGaugeFrame432 g f) f:=by
  intro i j p
  cases i with
  | inl i=>
    change Complex.exp (z/2) • S.coeff i.val j p=
      adMatrix (g i.val)*(Complex.exp (z/2) • S'.coeff i.val j (hS.shape i.val j p))*adMatrix ((f j)⁻¹)
    rw [hs,mul_smul_comm,smul_mul_assoc]
  | inr i=>
    change (if i.val=j then (1:Mat3) else 0)=adMatrix (f i.val)*(if i.val=j then (1:Mat3) else 0)*adMatrix ((f j)⁻¹)
    by_cases h:i.val=j
    · simp only [h,if_true]
      rw [mul_one,←adjoint_mul,mul_inv_cancel,adjoint_one]
    · simp only [h,if_false,mul_zero,zero_mul]

theorem actualOldNativeGramGaugeShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}{hP:ActualOldNativeFixedCountableShape432 P P'}
    {hB:ActualOldNativeFixedCountableShape432 B B'}{hH:ActualOldNativeFixedCountableShape432 H H'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativeGaugeShape432 hS g f)(hp:ActualOldNativeGaugeShape432 hP g g)
    (hb:ActualOldNativeGaugeShape432 hB g g)(hh:ActualOldNativeGaugeShape432 hH f f)(z:ℂ):
    ActualOldNativeGaugeShape432 (actualOldNativeGramShape432 hS hP hB hH z z)
      (actualOldNativeMixedGaugeFrame432 g f) (actualOldNativeMixedGaugeFrame432 g f):=by
  exact ((((actualOldNativeAFGaugeShape432 hs z).mul hb).mul hp).mul
    ((actualOldNativeAFGaugeShape432 hs (star z)).mul hb).adj).add
      (((actualOldNativeAGGaugeShape432 hs z).mul
        ((ActualOldNativeGaugeShape432.one f).add (hh.scale (-1)))).mul (actualOldNativeAGGaugeShape432 hs (star z)).adj)
theorem actualOldNativeCompressionProductGaugeShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {A A':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    {hS:ActualOldNativeFixedCountableShape432 S S'}{hP:ActualOldNativeFixedCountableShape432 P P'}
    {hB:ActualOldNativeFixedCountableShape432 B B'}{hH:ActualOldNativeFixedCountableShape432 H H'}
    {hA:ActualOldNativeFixedCountableShape432 A A'}
    {g:ActualOldNativeSpinSite432 n→SU2}{f:ActualOldNativeSpinSite432 m→SU2}
    (hs:ActualOldNativeGaugeShape432 hS g f)(hp:ActualOldNativeGaugeShape432 hP g g)
    (hb:ActualOldNativeGaugeShape432 hB g g)(hh:ActualOldNativeGaugeShape432 hH f f)
    (ha:ActualOldNativeGaugeShape432 hA (actualOldNativeMixedGaugeFrame432 g f) (actualOldNativeMixedGaugeFrame432 g f))(z ζ:ℂ):
    ActualOldNativeGaugeShape432 (actualOldNativeCompressionProductShape432 hS hP hB hH hA z z ζ ζ)
      (actualOldNativeMixedGaugeFrame432 g f) (actualOldNativeMixedGaugeFrame432 g f):=by
  classical
  exact ((actualOldNativeGramGaugeShape432 hs hp hb hh z).add
    ((ActualOldNativeGaugeShape432.one (actualOldNativeMixedGaugeFrame432 g f)).scale (-ζ))).mul ha
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionProductGaugeShape432

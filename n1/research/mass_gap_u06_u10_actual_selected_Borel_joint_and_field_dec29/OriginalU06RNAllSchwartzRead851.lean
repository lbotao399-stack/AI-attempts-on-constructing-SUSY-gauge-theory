import XuGap.OriginalU06RNCompactColumnRead851
import XuGap.OriginalRNClosureIntegrable851
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory Topology Filter
open scoped SchwartzMap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S:JointSpectrum H} {T:JointSpectrum K}
  (M:OriginalU06HeatFamily851 S) (N:OriginalU06HeatFamily851 T)
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hR:Continuous R)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hD:∀ x y,dist (R x) (R y)≤dist x y)
  (hW:∀ (j:ℕ) (x:OriginalU06RationalMomentum851),OriginalRNReadEq851 B R
    (actualWindowWave S 1 j (originalU06RationalMomentum851 x))
    (actualWindowWave T 1 j (originalU06RationalMomentum851 x)))
  (hI:∀ n,OriginalRNReadEq851 B R
     (originalU06Inverse851 S (originalU06Height851 n) (1+(n:ℝ)))
     (originalU06Inverse851 T (originalU06Height851 n) (1+(n:ℝ))))
  (hM:∀ n,OriginalRNReadEq851 B R (M.matrix (originalU06Height851 n)) (N.matrix (originalU06Height851 n)))
  (hBand:∀ j,OriginalRNReadEq851 B R (S.resolution.band j) (T.resolution.band j))

include hR hMul hP hAdd hSmul hA hS hD hW hI hM in
theorem originalU06RNCoarseSchwartzRead851 (f:SpaceTest) (j k:ℕ):
    OriginalRNReadEq851 B R (originalU06CoarseBlock851 M f j k) (originalU06CoarseBlock851 N f j k):=by
  let D:=Set.range originalU06RationalMomentum851
  let F:=originalU06CoarseIntegrand851 M j k
  let G:=originalU06CoarseIntegrand851 N j k
  have hC (x:Momentum) (hx:x∈D):OriginalRNReadEq851 B R (F x) (G x):=by
    obtain ⟨a,rfl⟩:=hx
    exact originalU06RNCoarseWaveRead851 M N B R hMul hP hW hI hM j k a
  have hF:Continuous F:=((actualWindowWave_cont S 1 zero_le_one j).mul continuous_const).mul
      ((actualWindowWave_cont S 1 zero_le_one k).comp continuous_neg)
  have hG:Continuous G:=((actualWindowWave_cont T 1 zero_le_one j).mul continuous_const).mul
      ((actualWindowWave_cont T 1 zero_le_one k).comp continuous_neg)
  exact originalRNDenseSmearIntegrable851 volume B R hR hAdd hSmul hA hS hD
    originalU06RationalMomentum_dense851 F G f hF hG f.continuous (originalU06Coarse_integrable851 M f j k)
    (fun x hx=>(hC x hx).choose) (fun x hx=>(hC x hx).choose_spec)

include hR hMul hP hAdd hSmul hA hS hD hW hI hM hBand in
theorem originalU06RNBlockSchwartzRead851 (f:SpaceTest) (j k:ℕ):
    OriginalRNReadEq851 B R (originalU06ActualBlock851 M f j k) (originalU06ActualBlock851 N f j k):=
  originalRNReadEq_mul851 B R hMul hP
    (originalRNReadEq_mul851 B R hMul hP (hBand j)
      (originalU06RNCoarseSchwartzRead851 M N B R hR hMul hP hAdd hSmul hA hS hD hW hI hM f j k))
    (hBand k)

include hR hMul hP hAdd hSmul hA hS hD hW hI hM hBand in
theorem originalU06RNColumnSchwartzRead851 (f:SpaceTest) (k:ℕ):
    OriginalRNReadEq851 B R ((originalU06RNFullRegister851 M f).cols k)
      ((originalU06RNFullRegister851 N f).cols k):=
  originalU06RNActualColumnRead851 M N B R hAdd hSmul hA hS hD f
    (originalU06RNBlockSchwartzRead851 M N B R hR hMul hP hAdd hSmul hA hS hD hW hI hM hBand f) k

#print axioms originalU06RNCoarseSchwartzRead851
#print axioms originalU06RNBlockSchwartzRead851
#print axioms originalU06RNColumnSchwartzRead851
end
end XuGap.NativeSchwartz

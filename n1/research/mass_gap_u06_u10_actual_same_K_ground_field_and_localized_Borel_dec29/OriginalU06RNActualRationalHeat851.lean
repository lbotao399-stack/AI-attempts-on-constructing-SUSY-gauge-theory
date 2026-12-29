import XuGap.OriginalRNPhysicalReadCode851
import XuGap.OriginalRNReadMultiplierNorm851
import XuGap.OriginalU06RationalHeatExact851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 {S:JointSpectrum H} (T:JointSpectrum K)
 (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
 (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)
 (M:OriginalU06HeatFamily851 S)
 (hMem:∀ r:ℚ,0<r→M.matrix r∈closure (range B))
 (hHeat:∀ r:ℚ,0≤r→OriginalRNReadEq851 B R (originalU06HeatOp851 S r) (originalU06HeatOp851 T r))

def originalU06RNActualRationalRead851 (r:ℚ):K→L[ℂ]K:=
  if hr:0<r then R ⟨M.matrix r,hMem r hr⟩ else 0

theorem originalU06RNActualRationalRead_eq851 (r:ℚ) (hr:0<r):
    OriginalRNReadEq851 B R (M.matrix r) (originalU06RNActualRationalRead851 B R M hMem r):=by
  refine ⟨hMem r hr,?_⟩
  rw [originalU06RNActualRationalRead851,dif_pos hr]

include hMul hP hHeat in
theorem originalU06RNActualRationalRead_comp851 (r t:ℚ) (hr:0<r) (hrt:r≤t):
    originalU06RNActualRationalRead851 B R M hMem t=
     originalU06HeatOp851 T ((t:ℝ)-(r:ℝ))*originalU06RNActualRationalRead851 B R M hMem r*
        originalU06HeatOp851 T ((t:ℝ)-(r:ℝ)):=by
  have hh:=hHeat (t-r) (sub_nonneg.mpr hrt)
  simp only [Rat.cast_sub] at hh
  have hR:=originalU06RNActualRationalRead_eq851 B R M hMem r hr
  have hT:=originalU06RNActualRationalRead_eq851 B R M hMem t (hr.trans_le hrt)
  have he:=M.compatibility r ((t:ℝ)-r) (by exact_mod_cast hr) (by exact_mod_cast sub_nonneg.mpr hrt)
  rw [show (r:ℝ)+((t:ℝ)-r)=t by ring] at he
  have h:=originalRNReadEq_mul851 B R hMul hP
     (originalRNReadEq_mul851 B R hMul hP hh hR) hh
  change OriginalRNReadEq851 B R
     (S.read (originalWordHeatSymbol851 ((t:ℝ)-(r:ℝ)))*M.matrix ↑r*S.read (originalWordHeatSymbol851 ((t:ℝ)-(r:ℝ)))) _ at h
  rw [←he] at h
  obtain ⟨ht,hv⟩:=hT
  obtain ⟨ht',hv'⟩:=h
  exact hv.symm.trans hv'

include hSmul hS hD in
theorem originalU06RNActualRationalRead_bound851 (r:ℚ) (hr:0<r) (hr1:r≤1):
    ‖originalU06RNActualRationalRead851 B R M hMem r‖≤M.C*((r:ℝ)⁻¹)^M.degree:=
  (originalRNReadEq_norm851 B R hSmul hS hD (originalU06RNActualRationalRead_eq851 B R M hMem r hr)).trans
    (M.heatBound r (by exact_mod_cast hr) (by exact_mod_cast hr1))

def originalU06RNActualHeat851:OriginalU06HeatFamily851 T:=
  originalU06RationalHeatFamily851 T (originalU06RNActualRationalRead851 B R M hMem)
    (originalU06RNActualRationalRead_comp851 T B R hMul hP M hMem hHeat)
    M.degree M.C M.nonneg (originalU06RNActualRationalRead_bound851 B R hSmul hS hD M hMem)

theorem originalU06RNActualHeatRead851 (r:ℚ) (hr:0<r):
    OriginalRNReadEq851 B R (M.matrix r)
      ((originalU06RNActualHeat851 T B R hMul hP hSmul hS hD M hMem hHeat).matrix r):=by
  change OriginalRNReadEq851 B R (M.matrix r)
    (originalU06RationalHeat851 T (originalU06RNActualRationalRead851 B R M hMem) r)
  rw [originalU06RationalHeat_exact851 T _ (originalU06RNActualRationalRead_comp851 T B R hMul hP M hMem hHeat) r hr]
  exact originalU06RNActualRationalRead_eq851 B R M hMem r hr

#print axioms originalU06RNActualRationalRead_eq851
#print axioms originalU06RNActualRationalRead_comp851
#print axioms originalU06RNActualRationalRead_bound851
#print axioms originalU06RNActualHeat851
#print axioms originalU06RNActualHeatRead851
end
end XuGap.NativeSchwartz

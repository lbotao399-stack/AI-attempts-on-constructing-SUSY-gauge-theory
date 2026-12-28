import XuGap.NativeSmoothBandVector947
import XuGap.NativeSmoothBandSpin947
namespace XuGap.NativeActualSmoothBand947
noncomputable section
open scoped BigOperators
open Finset Real XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947 XuGap.NativeOverlapGradientSymbol947
open XuGap.MagneticSpin947

def centeredAliases (k:ℕ) : Finset Alias :=
  Fintype.piFinset (fun _:Fin 4=>Finset.Icc (-(k:ℤ)) (k:ℤ))

theorem centeredAliases_zero (k:ℕ) : (0:Alias)∈centeredAliases k := by
  rw [centeredAliases,Fintype.mem_piFinset]
  intro i
  simp

/-- Literal centered integer alias representatives for width 2k+1
(in particular every original power of three); all q stay in original
centered Brillouin cube. -/
theorem centeredAliases_arg (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi)
    (r:Alias) (hr:r∈centeredAliases k) (i:Fin 4) :
    |aliasArg (2*k+1) p r i|≤Real.pi := by
  have hri:=Fintype.mem_piFinset.mp hr i
  rw [Finset.mem_Icc] at hri
  have hab : |(r i:ℝ)|≤k := abs_le.mpr ⟨by exact_mod_cast hri.1,by exact_mod_cast hri.2⟩
  unfold aliasArg
  have hN:0<((2*k+1:ℕ):ℝ):=by exact_mod_cast (show 0<2*k+1 by omega)
  rw [abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  have h := abs_add (p i) (2*Real.pi*(r i:ℝ))
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num :0≤(2:ℝ)),abs_of_pos Real.pi_pos] at h
  have hh:=mul_le_mul_of_nonneg_left hab (by positivity :0≤2*Real.pi)
  push_cast
  nlinarith only [h,hp i,hh]

def smoothBandWidth (k:ℕ) (p:Momentum) : Momentum :=
  smoothGraphVector (2*k+1) (centeredAliases k) p

def smoothBandOperator (k:ℕ) (p:Momentum) : Spin→L[ℂ]Spin :=
  if p=0 then 0 else graphOverlap (smoothBandWidth k p)

/-- Actual smooth four-convolution free band gradient energy uniformly
over every odd width, hence M=3^s. At origin the original filled
graph value is D_M(0)=0 rather than the punctured graph formula. -/
theorem smoothBandGradient_uniform (k:ℕ) (p:Momentum) (hp:∀ i,|p i|≤Real.pi) (v:Spin) :
    2*wilsonT p*‖v‖^2≤
      (16*Real.pi^2+16*(Real.pi^2/2+128*Real.pi^2*axisSum^4)^2)*‖smoothBandOperator k p v‖^2 := by
  classical
  by_cases h:p=0
  · subst p
    simp [smoothBandOperator,wilsonT,wilsonZ]
  · have hnorm : ‖p‖≠0:=fun h0=>h (norm_eq_zero.mp h0)
    have hc : 0≤Real.pi^2/2+128*Real.pi^2*axisSum^4 := by positivity
    have hv := smoothGraphVector_uniform (2*k+1) (by omega) (centeredAliases k)
      (centeredAliases_zero k) p hp hnorm (fun r hr=>centeredAliases_arg k p hp r hr)
    have hh := graphEnergy_gradient p (smoothBandWidth k p) _ hc hp hnorm hv
    rw [smoothBandOperator,if_neg h,graphOverlap_energy]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)

end
end XuGap.NativeActualSmoothBand947
#print axioms XuGap.NativeActualSmoothBand947.centeredAliases_zero
#print axioms XuGap.NativeActualSmoothBand947.centeredAliases_arg
#print axioms XuGap.NativeActualSmoothBand947.smoothBandGradient_uniform

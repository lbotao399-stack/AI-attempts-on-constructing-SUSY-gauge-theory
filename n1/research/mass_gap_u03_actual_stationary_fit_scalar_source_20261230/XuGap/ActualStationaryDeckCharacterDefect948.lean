import XuGap.ActualStationaryDeckCharacterPath948

/-! The actual sign-source block for any unitary deck character has
the original weighted defect, hence a common spectral gap.
Complex Bloch blocks need not themselves have a real structure. -/
noncomputable section
namespace XuGap.ActualStationaryDeckCharacterDefect948
open scoped BigOperators Matrix
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignWeightedDefect
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualStationaryNativeSignDefect948
open XuGap.ActualStationaryDeckCharacter948 XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryWeightedGramProduct948
variable {n:ℕ} [NeZero n]

theorem charU_star (q:Fin 4 → ℂ) (hq:∀i,‖q i‖=1) (U:Site n → Step → ColorMat)
    (h:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a))):
    ∀ x a,star (colorLift (charU q U x a):COp)=colorLift (charU q U (torusShift n x (stepVector a)) (opposite a)):=by
  intro x a
  have he (y:Site n) (s:Step):
      colorLift (charU q U y s)=phase q y (stepVector s) • colorLift (U y s):=colorLiftLM.map_smul _ _
  have hs:stepVector (opposite a)=-stepVector a:=eq_neg_of_add_eq_zero_right (stepVector_opposite a)
  rw [he,he,star_smul,h,phase_reverse_star q hq,hs]

def charSignSource (q:Fin 4 → ℂ) (k:ℕ) (A:Config n):=
  actualSignMatrix n k (charU q (nativeU A))

theorem char_hermitian (q:Fin 4 → ℂ) (hq:∀i,‖q i‖=1) (k:ℕ) (A:Config n):
    (charSignSource q k A).IsHermitian:=
  actualSignMatrix_hermitian n k _ (charU_norm q hq _ (native_norm A)) (charU_star q hq _ (native_star A))

theorem char_weighted_defect (q:Fin 4 → ℂ) (hq:∀i,‖q i‖=1) (k:ℕ) (A:Config n)
    (δ:ℝ) (hδ:0≤δ) (h:loops A δ):
    bound (fullWeight n) (charSignSource q k A*charSignSource q k A-1) (loss δ):=by
  let U:=charU q (nativeU A)
  let B:=physicalSignKernel n k U
  let E (x y:Site n):COp:=(∑ z,B x z*B z y)-(if x=y then 1 else 0)
  have hE:flatten E=charSignSource q k A*charSignSource q k A-1:=by
    unfold E B U charSignSource actualSignMatrix
    rw [flatten_sub,flatten_mul,flatten_one]
  have hc:∀ (x:Site n) (r s:Index),
    ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
      physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2:=by
    intro x r s
    unfold U
    rw [char_concat_norm q hq]
    exact native_concat hδ h x r s
  have hh:=physicalSignKernel_defect_fromConcat n k U δ hδ (charU_norm q hq _ (native_norm A)) hc
  have hR:=flatten_row E _ hh.1
  have hC:=flatten_col E _ hh.2
  have hEq:12*(8*δ*nativeMoment 2*nativeMoment 0)=loss δ:=by unfold loss;ring
  rw [hE,hEq] at hR hC
  exact ⟨hR,hC⟩

end XuGap.ActualStationaryDeckCharacterDefect948
end
#print axioms XuGap.ActualStationaryDeckCharacterDefect948.charU_star
#print axioms XuGap.ActualStationaryDeckCharacterDefect948.char_hermitian
#print axioms XuGap.ActualStationaryDeckCharacterDefect948.char_weighted_defect

import XuGap.NativeReflectedBandKernel947
namespace XuGap.NativeReflectedBandOperator947
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947 XuGap.NativeReflectedDirac947
open XuGap.NativeReflectedBandKernel947 XuGap.NativeReflectedBandVector947
open XuGap.ActualNativeBandKernel XuGap.ActualNativeBandOperatorMoments XuGap.ActualNativeBandCoefficient
open XuGap.ActualNativeBandHaar XuGap.ActualNativeHaarWeights

/-- Actual native spin operator conjugacy, not merely entrywise
fitted coefficient parity. S is the same Spin Pin linear map used
in the reflected continuum kernel sector. -/
theorem KOp_reflect (k:ℕ) (r:Index):
    KOp k (reflAlias r)*SCLM=SCLM*KOp k r:=by
  apply operator_ext
  intro i j
  rw [entryCLM_apply,entryCLM_apply]
  change KOp k (reflAlias r) (reflectSpin (basisSpin j)) i=
    reflectSpin (KOp k r (basisSpin j)) i
  have hs:=reflectSpin_basis (slotSwap j)
  rw [slotSwap_involution] at hs
  rw [hs,map_smul,PiLp.smul_apply,smul_eq_mul,KOp_basis_entry,K_reflect_entry,
    slotSwap_involution,reflectSpin_entry,KOp_basis_entry]
  calc
    _=slotSign (slotSwap j)*slotSign (slotSwap j)*
      (slotSign i*K k (slotSwap i) j r):=by ring_nf
    _=_:=by rw [slotSign_square,one_mul]

theorem KOp_reflected_value (k:ℕ) (r:Index) (u:Spin):
    KOp k (reflAlias r) (reflectSpin u)=reflectSpin (KOp k r u):=
  congrArg (fun A:Spin→L[ℂ]Spin=>A u) (KOp_reflect k r)

end
end XuGap.NativeReflectedBandOperator947
#print axioms XuGap.NativeReflectedBandOperator947.KOp_reflect
#print axioms XuGap.NativeReflectedBandOperator947.KOp_reflected_value

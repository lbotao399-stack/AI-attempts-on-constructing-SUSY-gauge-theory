import NativeExteriorBridge
import RawExteriorMap
import OldPairedPort
import NativeLinkedWedge
import ActualForwardRaw
set_option autoImplicit false
noncomputable section
namespace Paper.PairedRawAlgebraBridge
open YM.CF YM.CF.Fock YM.CF.Fock.NativeExteriorBridge
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2LinearParticleHole
open Matrix Finset Complex
open scoped Matrix Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable (N : ℕ+)
abbrev I (N : ℕ+) := PairSlot (pairCount N.val)
def donor (N : ℕ+) : Op (I N) := OldPairedPort.pairMatrixNative N (J N)

lemma donor_formula : donor N=pairMatrix (fun _ : Fin (pairCount N.val)=>1) := by
  ext i j
  exact native_pairJ_entry N i j
lemma donor_skew : (donor N)ᵀ= -donor N := by
  rw [donor_formula]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases b <;> fin_cases d <;> by_cases he:a=c <;>
    simp [pairMatrix,he,Ne.symm he]

/-- Actual J paired row: exactly a_i+s_i c_partner. -/
lemma raw_gen (i : I N) : RawSource.raw (donor N) i=rawPair i := by
  rw [donor_formula]
  unfold RawSource.raw rawPair prong
  congr 1
  rw [Finset.sum_eq_single (partner i)]
  · rcases i with ⟨a,b⟩
    fin_cases b <;> simp [pairMatrix,partner,pairSign]
  · intro j _ hj
    have hz : pairMatrix (fun _ : Fin (pairCount N.val)=>1) i j=0 := by
      rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
      fin_cases b <;> fin_cases d <;> by_cases he:a=c <;> simp_all [pairMatrix,partner]
    rw [Matrix.transpose_apply,hz,zero_smul]
  · simp

/-- Exact raw equality for every linear row, not just coordinate
monomials. Use the same source row linear combination. -/
lemma wave_row (f : I N→ℂ) (x : PFock (pairCount N.val)) :
    exteriorToWave (fieldLinear (nativePlus N.val) f x) =
      acts (RawExteriorMap.rawLinear (donor N) f) (exteriorToWave x) := by
  have hf : f=∑ i, f i • basisVec i := by
    funext j; simp [basisVec,Pi.single_apply]
  nth_rw 1 [hf]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  unfold RawExteriorMap.rawLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,act_sum,act_smul,raw_gen N,wave_old_raw]

/-- Full arbitrary exterior F, by the actual two raw algebra maps.
No use of centered Wick normalization as a multiplicative map. -/
theorem wave_field (F x : PFock (pairCount N.val)) :
    exteriorToWave (fieldExterior (nativePlus N.val) F x) =
      acts (RawExteriorMap.rawAlgebra (donor N) (donor_skew N) F) (exteriorToWave x) := by
  induction F generalizing x using CliffordAlgebra.left_induction with
  | algebraMap c => simp [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,act_smul,act_one]
  | add F G hF hG => simp only [map_add,LinearMap.add_apply,act_add,hF,hG]
  | ι_mul F f hF =>
    rw [map_mul,LinearMap.mul_apply,map_mul,act_mul]
    have hgen : fieldExterior (nativePlus N.val) (ExteriorAlgebra.ι ℂ f)=
        fieldLinear (nativePlus N.val) f := by
      unfold fieldExterior
      rw [ExteriorAlgebra.lift_ι_apply]
      rfl
    rw [hgen,wave_row N,hF]
    unfold RawExteriorMap.rawAlgebra
    rw [ExteriorAlgebra.lift_ι_apply]
    rfl

end Paper.PairedRawAlgebraBridge

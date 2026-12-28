import XuGap.TrialLimit

/-!
# Each transfer cell is a bounded linear map of a single compression
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (S e) (f : TimeTest) (j k : ℕ)

def transferCell : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous ({
    toFun := fun X : H →L[ℂ] H => lowMatrix S e (fun _ => X) f j k
    map_add' := by
      intro X Y
      rw [lowMatrix,lowMatrix,lowMatrix,← integral_add
        (lowMatrix_integrable S e (D := fun _ => X) f j k)
        (lowMatrix_integrable S e (D := fun _ => Y) f j k)]
      simp only [polynomialTable,mul_add,add_mul,smul_add]
    map_smul' := by
      intro z X
      simp only [lowMatrix,polynomialTable,mul_smul_comm,smul_mul_assoc,
        smul_comm _ z,integral_smul,RingHom.id_apply]
  } : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) (∫ t, ‖f t‖) (by
    intro X
    exact convolution_L1 volume f f.integrable (fun t =>
      block_norm _ X _ (S.slice_contract e j t 0) (S.slice_contract e k (-t) 0)))

theorem transferCell_apply :
    transferCell S e f j k (D (1+↑(j+k:ℕ))) = lowMatrix S e D f j k := rfl

#print axioms XuGap.transferCell_apply

end XuGap

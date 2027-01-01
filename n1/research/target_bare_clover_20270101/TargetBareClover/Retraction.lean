import TargetBareClover.Reader

/-! An explicit projection to the concrete centered image and the exact 26-by-26 identity. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion

def decoder : Bare →ₗ[ℂ] (Index → ℂ) :=
  LinearMap.pi fun l => read l.val

def encode : (Index → ℂ) →ₗ[ℂ] Bare :=
  Fintype.linearCombination ℂ fun l => centered l.val

theorem encode_eq (v : Index → ℂ) : encode v = reference (expand v) := by
  simp only [encode,Fintype.linearCombination_apply,expand,map_sum,map_smul,unit,reference_single]

theorem decode_encode (v : Index → ℂ) : decoder (encode v) = v := by
  funext l
  change read l.val (encode v) = v l
  rw [encode,Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,on_coordinates,smul_eq_mul]
  simp

theorem injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

def projection : Bare →ₗ[ℂ] Bare := encode.comp decoder

theorem reconstruct (u : Field → ℂ) : projection (reference u) = reference u := by
  have d : decoder (reference u) = reduce u := funext (recover u)
  rw [projection,LinearMap.comp_apply,d,encode_eq]
  have e := cancel (remainder u)
  rw [map_sub,sub_eq_zero] at e
  exact e.symm

theorem into_image (v : Bare) : projection v ∈ LinearMap.range reference :=
  ⟨expand (decoder v),(encode_eq _).symm⟩

theorem onto_image : LinearMap.range projection = LinearMap.range reference := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact into_image w
  · rintro ⟨w,rfl⟩
    exact ⟨_,reconstruct w⟩

theorem projection_idem (v : Bare) : projection (projection v) = projection v := by
  obtain ⟨u,h⟩ := into_image v
  rw [← h,reconstruct]

end
end TargetBareClover

#print axioms TargetBareClover.decoder
#print axioms TargetBareClover.encode
#print axioms TargetBareClover.encode_eq
#print axioms TargetBareClover.decode_encode
#print axioms TargetBareClover.injective
#print axioms TargetBareClover.projection
#print axioms TargetBareClover.reconstruct
#print axioms TargetBareClover.into_image
#print axioms TargetBareClover.onto_image
#print axioms TargetBareClover.projection_idem

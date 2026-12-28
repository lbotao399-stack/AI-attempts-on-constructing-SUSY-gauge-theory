import XuGap.RowRegularity

/-!
# At minimal degree only the restriction of the rows to zero modes matters
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {I K : Type*} [Fintype I]

def kernelRead (A : CBlock I) (B : Matrix K I ℂ) :
    LinearMap.ker A.mulVecLin →ₗ[ℂ] (K → ℂ) :=
  B.mulVecLin.comp (LinearMap.ker A.mulVecLin).subtype

theorem kernelRead_injective {A : CBlock I} {B : Matrix K I ℂ} (h : regularOnRows A B) :
    Function.Injective (kernelRead A B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  exact Subtype.ext (regularOnRows_invisible h (v := v.val) v.property hv)

theorem kernelRead_onto {A : CBlock I} {B : Matrix K I ℂ}
    (h : Function.Surjective (kernelRead A B)) : Function.Surjective B.mulVec := by
  intro u
  obtain ⟨v,hv⟩ := h u
  exact ⟨v.val,hv⟩

theorem kernelRead_regular {A : CBlock I} (ha : Aᵀ = -A) {B : Matrix K I ℂ}
    (h : Function.Bijective (kernelRead A B)) : regularOnRows A B := by
  intro v hv hw
  have he : A *ᵥ v = 0 := by
    apply dot_tests_zero
    intro y
    obtain ⟨z,hz⟩ := h.2 (B *ᵥ y)
    change B *ᵥ z.val = B *ᵥ y at hz
    have he := hw (y-z.val) (by rw [mulVec_sub,hz,sub_self])
    have ht : A *ᵥ z.val = 0 := z.property
    rw [sub_dotProduct,dotProduct_mulVec z.val,skew_kernel_left A ha ht,
      zero_dotProduct,sub_zero] at he
    exact he
  have hz : kernelRead A B ⟨v,he⟩ = kernelRead A B 0 := by
    rw [map_zero]
    exact hv
  exact congrArg Subtype.val (h.1 hz)

variable [Fintype K]

theorem kernelRead_minimal {A : CBlock I} (ha : Aᵀ = -A) (B : Matrix K I ℂ)
    (hc : finrank ℂ (LinearMap.ker A.mulVecLin) = Fintype.card K) :
    Function.Surjective B.mulVec ∧ regularOnRows A B ↔ Function.Bijective (kernelRead A B) := by
  refine ⟨fun h => ?_,fun h => ⟨kernelRead_onto h.2,kernelRead_regular ha h⟩⟩
  have hi := kernelRead_injective h.2
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hc.trans (finrank_pi ℂ).symm)).mp hi⟩

theorem kernelRead_exists [DecidableEq I] (A : CBlock I)
    (hc : finrank ℂ (LinearMap.ker A.mulVecLin) = Fintype.card K) :
    ∃ B : Matrix K I ℂ, Function.Bijective (kernelRead A B) := by
  let V := LinearMap.ker A.mulVecLin
  let T := LinearEquiv.ofFinrankEq (R := ℂ) V (K → ℂ) (hc.trans (finrank_pi ℂ).symm)
  obtain ⟨L,hL⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let B := LinearMap.toMatrix' (T.toLinearMap.comp L)
  have he : kernelRead A B = T.toLinearMap := by
    apply LinearMap.ext
    intro v
    change (LinearMap.toMatrix' (T.toLinearMap.comp L)) *ᵥ v.val = T v
    rw [representedMatrix]
    exact congrArg T (LinearMap.congr_fun hL v)
  exact ⟨B,by rw [he]; exact T.bijective⟩

end XuGap

#print axioms XuGap.kernelRead_injective
#print axioms XuGap.kernelRead_onto
#print axioms XuGap.kernelRead_regular
#print axioms XuGap.kernelRead_minimal
#print axioms XuGap.kernelRead_exists

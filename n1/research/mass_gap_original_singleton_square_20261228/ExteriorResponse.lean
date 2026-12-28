import XuGap.PairedOccupation

/-!
# Exact rank-two differences of the Gaussian polynomial

Linearity in an alternating matrix is asserted for its response
on simple bivectors at a fixed base point. A general finite change
of the quadratic form need not have that linearity.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*}

def wedgeStep (u v : I → ℂ) (F : CBlock I → ℂ) (A : CBlock I) :=
  F (A + exteriorPair u v) - F A

def exteriorResponse (F : CBlock I → ℂ) : Prop :=
  ∀ A, ∃ L : CBlock I →ₗ[ℂ] ℂ, ∀ u v, wedgeStep u v F A = L (exteriorPair u v)

variable {F G : CBlock I → ℂ}

theorem exteriorResponse.step (hf : exteriorResponse F) (u v : I → ℂ) :
    exteriorResponse (wedgeStep u v F) := by
  intro A
  obtain ⟨L,h⟩ := hf (A + exteriorPair u v)
  obtain ⟨M,g⟩ := hf A
  refine ⟨L-M,?_⟩
  intro w z
  rw [LinearMap.sub_apply,← h,← g]
  simp only [wedgeStep,add_right_comm A (exteriorPair w z) (exteriorPair u v)]
  ring

theorem exteriorResponse.sub (hf : exteriorResponse F) (hg : exteriorResponse G) :
    exteriorResponse (fun A => F A - G A) := by
  intro A
  obtain ⟨L,h⟩ := hf A
  obtain ⟨M,g⟩ := hg A
  refine ⟨L-M,?_⟩
  intro u v
  rw [LinearMap.sub_apply,← h,← g]
  unfold wedgeStep
  ring

theorem exteriorResponse.scale (hf : exteriorResponse F) (c : ℂ) :
    exteriorResponse (fun A => c * F A) := by
  intro A
  obtain ⟨L,h⟩ := hf A
  refine ⟨c • L,?_⟩
  intro u v
  rw [LinearMap.smul_apply,← h,smul_eq_mul,wedgeStep,wedgeStep,mul_sub]

theorem exteriorResponse.neg_right (hf : exteriorResponse F) (A : CBlock I) (u v : I → ℂ) :
    wedgeStep u (-v) F A = -wedgeStep u v F A := by
  obtain ⟨L,h⟩ := hf A
  have he : exteriorPair u (-v) = -exteriorPair u v := by
    ext
    simp only [exteriorPair,sub_apply,neg_apply,vecMulVec_apply,Pi.neg_apply]
    ring
  rw [h,h,he,map_neg]

variable [Fintype I] [DecidableEq I] {N k : ℕ}

theorem wedgeStep_word (o : I ≃ Fin N) (hn : 0 < N) (u v : I → ℂ)
    (A : CBlock I) (B : Matrix (Fin k) I ℂ) :
    wedgeStep u v (fun M => slotWord o M B) A = slotWord o A (appendedRows B u v) := by
  have h := exterior_affine o hn A B u v 1
  rw [one_smul,one_mul] at h
  rw [wedgeStep,h,add_sub_cancel_left]

theorem slotResponse (o : I ≃ Fin N) (hn : 0 < N) (B : Matrix (Fin k) I ℂ) :
    exteriorResponse (fun M => slotWord o M B) := by
  intro A
  let L : CBlock I →ₗ[ℂ] ℂ :=
    { toFun := slotPair o A B
      map_add' := by
        intro M R
        simp only [slotPair,add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro s M
        simp only [slotPair,smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply] }
  refine ⟨(1/2:ℂ) • L,?_⟩
  intro u v
  rw [wedgeStep_word o hn,LinearMap.smul_apply,smul_eq_mul]
  exact (slotPair_exterior o hn A B u v).symm

end XuGap

#print axioms XuGap.exteriorResponse.step
#print axioms XuGap.exteriorResponse.sub
#print axioms XuGap.exteriorResponse.scale
#print axioms XuGap.exteriorResponse.neg_right
#print axioms XuGap.wedgeStep_word
#print axioms XuGap.slotResponse

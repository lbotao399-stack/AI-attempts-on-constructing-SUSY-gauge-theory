import ThermalReading
import YM.CF.Reflect.Paint

/-! # The real one-particle implementer for arbitrary antiperiodic seams

The spin factor is γ₃γ₅. Reflection changes the cut, so a site sign
at the reflected index is needed to return to the actual seam.
-/
namespace Paper.Reflection
open Occupied Matrix YM.CF YM.CF.Fock YM.CF.Mir
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

def seamOrientation : ℂ := if (cut 3).val < N.val/2 then 1 else -1

theorem seamOrientation_star : star (seamOrientation cut) = seamOrientation cut := by
  unfold seamOrientation
  split <;> simp

theorem seamOrientation_sq : seamOrientation cut * seamOrientation cut = 1 := by
  unfold seamOrientation
  split <;> simp

def reflectionSign (p : Component N) : ℂ :=
  -timeSign p.2.1 * edging cut (mirrorCut cut) (coarseMirror p.1) * seamOrientation cut

theorem reflectionSign_star (p : Component N) : star (reflectionSign cut p) = reflectionSign cut p := by
  rw [reflectionSign,star_mul',star_mul',star_neg,timeSign_star,edging_r,seamOrientation_star]

theorem reflectionSign_sq (p : Component N) : reflectionSign cut p * reflectionSign cut p = 1 := by
  rw [reflectionSign,mul_mul_mul_comm,seamOrientation_sq,mul_one,mul_mul_mul_comm,neg_mul_neg,timeSign_sq,edging_n,one_mul]

def reflectionMatrix : FieldOp N := Matrix.of fun p q =>
  if timeComponent (mirrorEquiv N) p = q then reflectionSign cut p else 0

theorem reflectionMatrix_star : star (reflectionMatrix cut) = (reflectionMatrix cut)ᵀ := by
  ext i j
  simp only [Matrix.star_apply,reflectionMatrix,Matrix.of_apply,transpose_apply,apply_ite star,
    reflectionSign_star,star_zero]

theorem reflectionMatrix_apply (A : FieldOp N) (p q : Component N) :
    (reflectionMatrix cut * A * (reflectionMatrix cut)ᵀ) p q =
      reflectionSign cut p * reflectionSign cut q *
        A (timeComponent (mirrorEquiv N) p) (timeComponent (mirrorEquiv N) q) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,reflectionMatrix,Matrix.of_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

def reflectionUnit : UNI (Component N) := by
  have h : reflectionMatrix cut * star (reflectionMatrix cut) = 1 := by
    rw [reflectionMatrix_star]
    have e := reflectionMatrix_apply cut 1
    rw [mul_one] at e
    ext i j
    simp only [e,Matrix.one_apply,Equiv.apply_eq_iff_eq]
    split
    · subst j
      rw [reflectionSign_sq,mul_one]
    · rw [mul_zero]
  exact ⟨_,mul_eq_one_comm.mp h,h⟩

theorem reflectionUnit_apply (A : FieldOp N) (p q : Component N) :
    twist (reflectionUnit cut) A p q = reflectionSign cut p * reflectionSign cut q *
        A (timeComponent (mirrorEquiv N) p) (timeComponent (mirrorEquiv N) q) := by
  rw [twist_formula,show (reflectionUnit cut).val = reflectionMatrix cut from rfl,
    reflectionMatrix_star,reflectionMatrix_apply]

theorem reflectionUnit_wilson (U : GaugeField (N*2)) :
    twist (reflectionUnit cut) (hermitianWilson cut (fermionLinks (mirrorFineLinks U))) =
      -hermitianWilson cut (fermionLinks U) := by
  have he := timePull_hermitianWilson cut (mirrorCut cut) (fermionLinks U)
    (mirrorLinks (fermionLinks U)) (mirrorEquiv N) (mirror_hopping cut (fermionLinks U))
  rw [fermionLinks_mirror,← he]
  ext p q
  rw [reflectionUnit_apply,timePull_apply,cut_wilson cut (mirrorCut cut),
    reflectionSign,reflectionSign,mul_mul_mul_comm _ (seamOrientation cut) _ (seamOrientation cut),
    seamOrientation_sq,mul_one]
  change -timeSign p.2.1 * edging cut (mirrorCut cut) (coarseMirror p.1) *
      (-timeSign q.2.1 * edging cut (mirrorCut cut) (coarseMirror q.1)) * _ =
    timeSign p.2.1 * timeSign q.2.1 * (edging cut (mirrorCut cut) (coarseMirror p.1) *
      edging cut (mirrorCut cut) (coarseMirror q.1) * _)
  ring

theorem reflectionUnit_diagonal (s : Finset (Component N)) :
    twist (reflectionUnit cut) (cutM s) =
      cutM (Finset.univ.filter fun p => timeComponent (mirrorEquiv N) p ∈ s) := by
  ext i j
  simp only [reflectionUnit_apply,cutM,Matrix.diagonal_apply,
    Equiv.apply_eq_iff_eq]
  by_cases h : i=j
  · subst j
    simp only [if_true,reflectionSign_sq,one_mul,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [h]

theorem reflectionUnit_reference :
    twist (reflectionUnit cut) (cutM (referenceSet N)ᶜ) = cutM (referenceSet N) := by
  rw [reflectionUnit_diagonal]
  apply congrArg
  ext ⟨x,s,a⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,referenceSet,
    timeComponent_apply]
  fin_cases s <;> decide

theorem reflectionUnit_pair : congrC (reflectionUnit cut) (physicalJ N) = physicalJ N := by
  have ht (s t : Fin 4) : timeSign s * timeSign t * realForm (timeSpin s) (timeSpin t) =
      realForm s t := by
    fin_cases s <;> fin_cases t <;> simp [timeSign,realForm,timeSpin]
  unfold congrC
  change reflectionMatrix cut * physicalJ N * (reflectionMatrix cut)ᵀ = _
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  rw [reflectionMatrix_apply,physicalJ]
  simp only [timeComponent_apply,onSpin,Matrix.of_apply,Equiv.apply_eq_iff_eq,reflectionSign]
  by_cases h : x=y
  · subst y
    rw [if_pos rfl,if_pos rfl,mul_mul_mul_comm _ (seamOrientation cut) _ (seamOrientation cut),
      seamOrientation_sq,mul_one,mul_mul_mul_comm (-timeSign s) _ (-timeSign t),neg_mul_neg,edging_n,mul_one,← mul_assoc,ht]
  simp [h]

end
end Paper.Reflection

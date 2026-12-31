import ChargeLimit.CubeNormalize
import ChargeLimit.CubeCompressedTrace

/-! The two bare currents use both orders of each curvature pair.
The packed matrices therefore have a common factor two. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
variable {Z : Normalizer}

lemma Equivariant.trace_compose (h : Equivariant Z) (ha : Current c A) :
    project (compose c A Z) = compose c (project A) Z := by
  have hk := h.compose_current ha
  apply (project_rows hk.rows).ext (unpack_rows _ _)
  rw [← hk.rows.trace_eq,pack_compose,pack_unpack,← ha.rows.trace_eq,Matrix.mul_assoc]

lemma compose_zero (c : Bool) (Z : Normalizer) :
    compose c 0 Z = 0 := by
  have hz : Current c 0 := (space c).zero_mem
  apply (unpack_rows _ _).ext hz.rows
  rw [pack_unpack,map_zero,Matrix.zero_mul]

def scaleS (c : Bool) (Z : Normalizer) := left c (compose c (S c) Z)
def scaleT (c : Bool) (Z : Normalizer) := right c (compose c (T c) Z)

theorem Equivariant.first (h : Equivariant Z) (c : Bool) :
    pack c (S c) * Z = scaleS c Z • pack c (S c) := by
  have hs := h.compose_current (S_current c)
  have he := hs.traceless (by rw [h.trace_compose (S_current c),project_S,compose_zero])
  rw [← pack_compose,he,map_smul]
  rfl

theorem Equivariant.second (h : Equivariant Z) (c : Bool) :
    pack c (T c) * Z = scaleT c Z • pack c (T c) := by
  have hs := h.compose_current (T_current c)
  have he := hs.pure_trace (by rw [h.trace_compose (T_current c),project_T])
  rw [← pack_compose,he,map_smul]
  rfl

def full (c : Bool) (A : Kernel) : Coeff := (2:ℂ) • pack c A

theorem Equivariant.diagonal (h : Equivariant Z) (hu : IsUnit Z) (c : Bool) :
    scaleS c Z ≠ 0 ∧ scaleT c Z ≠ 0 ∧
    full c (S c) * Z = scaleS c Z • full c (S c) ∧
    full c (T c) * Z = scaleT c Z • full c (T c) := by
  refine ⟨scalar_ne hu (packed_ne (S_current c) (S_ne c)) (h.first c),
    scalar_ne hu (packed_ne (T_current c) (T_ne c)) (h.second c),?_,?_⟩
  · rw [full,Matrix.smul_mul,h.first,smul_comm]
  rw [full,Matrix.smul_mul,h.second,smul_comm]

end ChargeLimit.Cube

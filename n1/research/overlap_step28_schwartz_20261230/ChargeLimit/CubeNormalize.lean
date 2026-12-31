import ChargeLimit.CubeSystem

/-! A hypothesis on the actual 24 by 24 normalization, before
composition with a current. Commutation is required only for the
six specified matrices. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

abbrev Normalizer := Matrix Input Input ℂ

def Equivariant (Z : Normalizer) :=
  ∀ i j : Fin 4, i < j → X i j * Z = Z * X i j

variable {Z : Normalizer}

lemma packed_ne (h : Current c A) (ha : A ≠ 0) : pack c A ≠ 0 := by
  intro he
  have hz : Current c 0 := (space c).zero_mem
  exact ha (h.rows.ext hz.rows (by rw [he,map_zero]))

lemma normalize_ne (hu : IsUnit Z) {C : Coeff} (h : C ≠ 0) : C * Z ≠ 0 := by
  obtain ⟨w,rfl⟩ := hu
  intro e
  have he := congrArg (fun D : Coeff => D * (↑(w⁻¹) : Normalizer)) e
  rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] at he
  exact h he

lemma Equivariant.preserves (h : Equivariant Z) {C : Coeff} (hc : Intertwines c C) :
    Intertwines c (C * Z) := by
  intro i j hij
  rw [← Matrix.mul_assoc,hc i j hij,Matrix.mul_assoc,h i j hij,Matrix.mul_assoc]

def compose (c : Bool) (A : Kernel) (Z : Normalizer) :=
  unpack c (pack c A * Z)

lemma pack_compose (c : Bool) (A : Kernel) (Z : Normalizer) :
    pack c (compose c A Z) = pack c A * Z := pack_unpack _ _

lemma Equivariant.compose_current (h : Equivariant Z) (ha : Current c A) :
    Current c (compose c A Z) := (h.preserves ha.pack).unpack

lemma scalar_ne (hu : IsUnit Z) {C : Coeff} (hc : C ≠ 0) {z : ℂ}
    (he : C * Z = z • C) : z ≠ 0 := by
  intro hz
  apply normalize_ne hu hc
  rw [he,hz,zero_smul]

end ChargeLimit.Cube

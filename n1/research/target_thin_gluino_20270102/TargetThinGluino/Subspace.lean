import TargetThinGluino.Rotate

/-! The local equation space uses the actual overlap matrix at one gauge field. Only the differentiated row must be nearby. Auxiliary rows may use the entire lattice. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction
def equationSpace (t : ℕ) (x : Lattice N) (U : Links N) : Submodule ℂ (Grassmann N) :=
  Submodule.span ℂ {A | ∃ (i : Component N) (P : Rows (Component N)),
    distance i.1 x ≤ t ∧ A =
      foldAux (charge N) (corrected (charge N) (dirac U) i P)}

def slot (M : Matrix (Component N) (Component N) ℂ)
    (L R : Grassmann N) : Grassmann N →ₗ[ℂ] ℂ where
  toFun A := berezinOn (gaussianOn M * (L * (A * R)))
  map_add' _ _ := by simp only [add_mul, mul_add, map_add]
  map_smul' _ _ := by
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, RingHom.id_apply]

theorem slot_parity (M : Matrix (Component N) (Component N) ℂ)
    (L R A : Grassmann N) :
    slot M L R (gluinoParity A) = slot M (gluinoParity L) (gluinoParity R) A := by
  change berezinOn (gaussianOn M * (L * (gluinoParity A * R))) = _
  rw [← parity_gaussian, map_mul gluinoParity, map_mul gluinoParity, parity_twice]
  rfl

theorem in_equation {U : Links N} {x : Lattice N} {t : ℕ}
    (hc : IsCutoff c) (hw : wilsonWeight β c U ≠ 0)
    {L R A : Grassmann N}
    (hf : ∀ i : Component N, distance i.1 x ≤ t → absent i L ∧ absent i R)
    (hA : A ∈ equationSpace t x U) :
    slot (charge N * dirac U) L R A = 0 := by
  induction hA using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨i,P,hi,rfl⟩ := hY
    exact middle_zero hc U hw P (hf i hi).1 (hf i hi).2
  | zero => exact map_zero _
  | add _ _ _ _ he hg => rw [map_add, he, hg, add_zero]
  | smul a _ _ he => rw [map_smul, he, smul_zero]

theorem seam_equation {U : Links N} {x : Lattice N} {t : ℕ}
    (hc : IsCutoff c) (hw : wilsonWeight β c U ≠ 0)
    {L R A : Grassmann N}
    (hf : ∀ i : Component N, distance i.1 x ≤ t → absent i L ∧ absent i R)
    (hA : A ∈ equationSpace t x U) :
    slot (charge N * dirac U) L R (gluinoParity A) = 0 := by
  rw [slot_parity]
  exact in_equation hc hw (fun i hi => ⟨(hf i hi).1.parity, (hf i hi).2.parity⟩) hA

end
end TargetThinGluino

#print axioms TargetThinGluino.equationSpace
#print axioms TargetThinGluino.slot
#print axioms TargetThinGluino.slot_parity
#print axioms TargetThinGluino.in_equation
#print axioms TargetThinGluino.seam_equation

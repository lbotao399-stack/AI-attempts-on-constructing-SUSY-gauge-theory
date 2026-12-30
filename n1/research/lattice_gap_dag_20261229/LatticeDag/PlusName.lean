import LatticeDag.Xi
import LatticeDag.Renorm
import LatticeDag.Names

/-!
# The name of `φ`

The note normalizes `φ = M_+` [OA Supercharge algebra (13)-(16)]: `φ` is the field of the plus bilinear by definition. So this is a condition on the
list of names, not a leaf. That this `φ` has the properties of the multiplet is `Charges.ChiralLabels`.
-/

noncomputable section
open LatticeGap LatticeGap.Xi

namespace LatticeDag.Xi
variable {P : Programme}

/-- **Choice, not a leaf.** The label with the name `φ` is a multiple of the plus bilinear. -/
def PlusName (n : FieldNodes.Names) : Prop := ∃ c : ℂ, c ≠ 0 ∧ n.φ.1 = c • classicalZero.mkQ plusRaw

/-- With this choice of the name the leaf is proved. -/
theorem phiIsPlus_of_name {n : FieldNodes.Names} (named : FieldNodes.Named P n) (h : PlusName n) : PhiIsPlus P := by
  intro s _ V hV
  obtain ⟨c, c0, e⟩ := h
  have k : V = c⁻¹ • n.φ := Subtype.ext (by rw [Submodule.coe_smul, e, hV, smul_smul, inv_mul_cancel₀ c0, one_smul])
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [k, map_smul, (named s).φ]⟩

/-- The label of the plus bilinear is a multiple of `φ` in each limit. -/
theorem plus_of_name {X : Auxiliary P} {n : FieldNodes.Names} (named : FieldNodes.Named P n) (h : PlusName n) (r : OneMap.PlusClause X) :
    ∃ V, PlusExact X V ∧ ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∃ z : ℂ, (P.limit s).read V = z • (P.limit s).T.φ := by
  obtain ⟨c, c0, V, e, x⟩ := r
  refine ⟨V, x, fun s e0 => ?_⟩
  obtain ⟨z, -, hz⟩ := phiIsPlus_of_name named h s e0 (c⁻¹ • V) (by rw [Submodule.coe_smul, e, smul_smul, inv_mul_cancel₀ c0, one_smul])
  exact ⟨c * z, by rw [mul_smul, ← hz, map_smul, smul_smul, mul_inv_cancel₀ c0, one_smul]⟩

end LatticeDag.Xi
#print axioms LatticeDag.Xi.phiIsPlus_of_name
#print axioms LatticeDag.Xi.plus_of_name

import D4Bridge.WickLaws

/-! Restrict the actual derivatives, coordinate products and cutoff gradients to the common space of smooth annular shapes. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000

abbrev AnnularShape := ↥fixedAnnulus

def annularD (i j : Fin 2) : Module.End ℂ AnnularShape :=
  (wickPartial i j).restrict (p := fixedAnnulus) (q := fixedAnnulus)
    (fun _ h => wick_annular (fun v => shape_annulus_deriv v h) i j)

def annularX (i j : Fin 2) : Module.End ℂ AnnularShape where
  toFun f := ⟨wickCoordinate i j * f.val,shape_annulus_mul _ f.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def annularF (i j : Fin 2) : AnnularShape :=
  ⟨wickPartial i j annularCut,wick_annular shape_cutoff_deriv i j⟩

theorem annular_cross (i j k l : Fin 2) :
    annularD i j (annularF k l) = annularD k l (annularF i j) := by
  exact Subtype.ext (wick_symmetric i j k l annularCut)

theorem annular_commutes (i j k l : Fin 2) (f : AnnularShape) :
    annularD i j (annularX k l f) = annularX k l (annularD i j f) +
      if i = k ∧ j = l then f else 0 := by
  apply Subtype.ext
  change wickPartial i j (wickCoordinate k l * f.val) =
    wickCoordinate k l * wickPartial i j f.val + (if i=k ∧ j=l then f else 0 : AnnularShape).val
  rw [wick_product,wick_coordinate]
  simp only [Prod.mk.injEq]
  split <;> simp [add_comm]

#print axioms XuGap.NativeSchwartz.AnnularShape
#print axioms XuGap.NativeSchwartz.annularD
#print axioms XuGap.NativeSchwartz.annularX
#print axioms XuGap.NativeSchwartz.annularF
#print axioms XuGap.NativeSchwartz.annular_cross
#print axioms XuGap.NativeSchwartz.annular_commutes
end XuGap.NativeSchwartz

import TargetThinNull.Connected

/-! The finite list is evaluated before taking norms. Zero weights do not change the support test. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {A : Type} {l : ℕ}

theorem add_rows (F : Word A → ℂ) (b : Fin l → ℂ) (D : Fin l → SumOf A) :
    applySum F (combination b D) = ∑ j, b j * applySum F (D j) := by
  simp only [applySum,combination,TargetThinQuotient.scale,List.map_flatten,List.map_ofFn,
    Function.comp_def,List.sum_flatten,List.sum_ofFn,List.map_map,
    List.sum_map_mul_left, mul_assoc]

theorem right_row (F : Word A → ℂ) (D : SumOf A) (q : Word A) :
    applySum F (extend D q) = applySum (fun w => F (w ++ q)) D := by
  simp [applySum,extend,Function.comp_def]

theorem linear (F : Word A → ℂ) (b : Fin l → ℂ) (D : Fin l → SumOf A) (q : Word A) :
    connected F (combination b D) q = ∑ j, b j * connected F (D j) q := by
  simp only [connected,right_row,add_rows,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,mul_assoc]

end
end TargetThinNull

#print axioms TargetThinNull.add_rows
#print axioms TargetThinNull.right_row
#print axioms TargetThinNull.linear

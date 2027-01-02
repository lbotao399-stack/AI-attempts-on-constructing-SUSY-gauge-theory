import TargetThinGluino.AbsentOps
import TargetThinVolume.Numerator
import TargetReconstruction.TargetLabels.Ops

/-! The locality statement uses the entire fitted row at each site, including the bilinear subtraction. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

theorem off_site {N : ℕ+} {x : Lattice N} {i : Component N} (h : x ≠ i.1)
    (U : GaugeField (N*2)) (r : Paper.Field) : absent i (latticeField x U r) := by
  have k (α : Fin 4) (a : Fin 3) : absent i (gluino (x, α, a)) := by
    intro j hx _
    have d : (x, α, a) ≠ j := fun E => h ((congrArg Prod.fst E).trans hx)
    change subst (Paper.drop j) (gen (x, α, a)) = gen (x, α, a)
    rw [drop_gen, if_neg d]
  intro j hx ha
  cases r <;> simp only [latticeField, map_sub, map_sum, map_smul, map_mul, map_nsmul, map_one,
    fun α a => k α a j hx ha]

theorem off_row (X : RawArray p K Z) (m n : ℕ)
    {x : Lattice (K m n)} {i : Component (K m n)} (h : x ≠ i.1)
    (U : GaugeField (K m n * 2)) (u : Paper.Field → ℂ) :
    absent i (X.Φ m n (X.b u) x U) := by
  rw [label_sum X.b u]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, X.target]
  refine absent_sum _ fun l _ => absent.smul _ ?_
  exact absent_sum _ fun r _ => (off_site h U r).smul _

end
end TargetThinGluino

#print axioms TargetThinGluino.off_site
#print axioms TargetThinGluino.off_row

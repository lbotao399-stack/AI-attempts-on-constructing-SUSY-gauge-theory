import TargetThinRank.Source

/-! Integration of an ordered microscopic polynomial. The same linear combination applies on the right of every row. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {k : ℕ+} {β : ℝ} {c : SU2 → ℝ} {ν : ℕ}

theorem tame_sum {I : Type} {f : I → Observable k} (h : ∀ i, Tame (f i)) (s : Finset I) :
    Tame (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact tame_const _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem finite_integral {I : Type} {f : I → Observable k} (hc : IsCutoff c)
    (h : ∀ i, Tame (f i)) (s : Finset I) :
    latticeIntegral β c (∑ i ∈ s, f i) = ∑ i ∈ s, latticeIntegral β c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    simpa only [zero_smul,zero_mul] using scale_raw c β 0 (0 : Observable k)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,TargetThinNull.add hc β (h i) (tame_sum h s),ih]

theorem combine (hc : IsCutoff c) {f : Fin ν → Observable k} (h : ∀ i, Tame (f i))
    (a : Fin ν → ℂ) :
    latticeIntegral β c (∑ i, a i • f i) = ∑ i, a i * latticeIntegral β c (f i) := by
  rw [finite_integral hc (f := fun i => a i • f i) (fun i => constant_multiple _ (h i))]
  simp only [scale_raw]

theorem right (hc : IsCutoff c) {f : Fin ν → Observable k} (h : ∀ i, Tame (f i))
    {W : Observable k} (w : Tame W) (a : Fin ν → ℂ) :
    latticeIntegral β c ((∑ i, a i • f i) * W) = ∑ i, a i * latticeIntegral β c (f i * W) := by
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc]
  exact combine hc (f := fun i => f i * W) (fun i => (h i).mul w) a

end
end TargetThinRows

#print axioms TargetThinRows.tame_sum
#print axioms TargetThinRows.finite_integral
#print axioms TargetThinRows.combine
#print axioms TargetThinRows.right

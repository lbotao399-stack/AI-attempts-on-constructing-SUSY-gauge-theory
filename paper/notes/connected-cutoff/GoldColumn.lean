import GoldRetained

/-! # An exact continuous representative of every separated mixed column -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ)
variable (i d : ℕ)
variable {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
    {j : ℕ} (x : Fin j → Lattice (cell m B R.L (i+(d+1)))) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ) {a : ℝ} (ha : 0 < a)
include h hD hx ha

/-- The cost uses the last retained kernel and the physical bilinears
at subsets of x. Earlier blocking steps add no multiplicative factor. -/
theorem retainedBeam_column (z : Orbit (cell m B R.L i) → ℂ)
    (hz : z =ᵐ[city _] retainedBeam G m B β i (d+1) b w (fun _ => 1)) :
    let O := column x l Z
    let v := ∫ s, z s ∂city _
    let r := Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))
    v ≠ 0 ∧ ∃ g : C(GaugeField (cell m B R.L i * 2), ℂ),
      (∀ᵐ s ∂city _, z s * g (readLinks s) = retainedBeam G m B β i (d+1) b w O s) ∧
      Integrable (fun s => z s * g (readLinks s)) (city _) ∧
      (∫ s, z s * g (readLinks s) ∂city _) / v = expectation b w O ∧
      ∀ U, ‖g U‖ ≤ r^2 *
        ((∏ n, ∑ p, ‖Z (l n) p‖ * pairedFactor a p) * Real.sqrt j.factorial) *
        diagonalSum x a (expectation b w) := by
  intro O v r
  have ho : Tame O := column_tame x l Z
  obtain ⟨g,hg,he,_⟩ := retainedBeam_continuous G m B β i d h ho
  have hp : (fun s => z s * g (readLinks s)) =ᵐ[city _] retainedBeam G m B β i (d+1) b w O := by
    filter_upwards [hz] with s hzs
    rw [hzs,he]
  refine ⟨?_,g,hp,(retainedBeam_total G m B β i (d+1) h ho).1.congr hp.symm,?_,?_⟩
  · unfold v
    rw [integral_congr_ae hz]
    exact (retainedBeam_expectation G m B β i (d+1) h ho).1
  · unfold v
    rw [integral_congr_ae hp,integral_congr_ae hz]
    exact (retainedBeam_expectation G m B β i (d+1) h ho).2
  · intro U
    let s : Orbit (cell m B R.L i) := (portLinks U,Classical.arbitrary _)
    change ‖g (readLinks s)‖ ≤ _
    rw [hg]
    refine retainedBeam_diagonal G m B β i d h hD x a ho ?_ ?_ s
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (pairedFactor_nonneg ha _)) (Real.sqrt_nonneg _)
    · intro V hV
      rw [mul_assoc]
      exact local_column_bound _ _ hV V ha x hx l Z (diagonalSum_nonneg x a _)
        (diagonalSum_bound x a _ _ V)

end
end Paper.Occupied

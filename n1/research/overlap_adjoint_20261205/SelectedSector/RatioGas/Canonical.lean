import RatioGas.Band

/-! Original real coupling, including equality of reference and running coupling. The complex dimension multiplier is exactly one. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate radius distance roster absolute)
open ActiveLaw (Integrated)
open RatioWords (Matching Prepared)
open Filter Topology
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t r T ρ μ M : ℝ}

open RatioSupport (support)
open PhysicalWindows (cell)

def Canonical (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (t ρ μ M : ℝ) : Prop :=
  let K := absolute l ρ μ M + 1/(2*M)
  let σ := PhysicalWindows.decay ρ μ M M
  let π := cell l m (AxialCopies.center l)
  ∀ α : ℝ, 0 ≤ α → ∀ᶠ g : ℝ in 𝓝[>] 0,
    ∀ r : ℕ, (Real.log ((g^2)⁻¹))^2 / 2 ≤ r →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        let A := fullSelectedGram W Y
        let j := fullSelectedSource W Y
        let β := (((g^2)⁻¹:ℝ):ℂ)
        let L := allowance σ K r
        Integrated W Y O ∧ Matching W Y O ∧ RatioWords.Marginal A O M K ∧
          (∀ {J : Type} [Fintype J] [DecidableEq J] (loc : J ↪ Coordinate (l*m)),
            MayerSeries.All A O j β g loc K ∧
            Control (support π 20 r loc) r
              (fun q => Real.exp (2+8*K)*ratioPrice A O j β g loc q) α L ∧
            Bounds (support π 20 r loc) r (MayerSeries.charge A O j β g loc K) α L 1) ∧
          GeneratedSeries.Series W.active A O j β g t K ∧
          Generated π 20 r W.active A O j β g t K α L

theorem canonical (s : Stage W Y t ρ μ M T) : Canonical W Y t ρ μ M := by
  intro α ha
  filter_upwards [s 20 α 1 1 1 ha zero_lt_one zero_lt_one,self_mem_nhdsWithin] with g h h0
  change 0 < g at h0
  intro r low
  have w := h r g (((g^2)⁻¹:ℝ):ℂ) low (by rw [one_mul])
    (by rw [RatioWords.reciprocal h0,norm_one])
    (by rw [Complex.ofReal_re]; positivity)
    (by rw [Complex.ofReal_re,inv_mul_cancel₀ (by positivity),inv_one])
  simp only [one_mul] at w
  obtain ⟨hr,a,b,p,u,_,v,y⟩ := w
  refine ⟨hr,a,b,p,?_,v,y⟩
  intro J _ _ loc
  exact ⟨(u loc).1,(u loc).2.1,(u loc).2.2.2⟩

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.Canonical
#print axioms XuGap.RatioGas.canonical

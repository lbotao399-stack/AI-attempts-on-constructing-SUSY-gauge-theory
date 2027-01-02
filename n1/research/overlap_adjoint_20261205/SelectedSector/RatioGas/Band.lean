import RatioGas.Generated

/-! Intersect thresholds for the common coefficients, exact integrals and connected selections at integer window radius. -/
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

def Stage (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (t ρ μ M T : ℝ) : Prop :=
  let K := absolute l ρ μ M + 1/(2*M)
  let σ := PhysicalWindows.decay ρ μ M M
  let π := cell l m (AxialCopies.center l)
  ∀ H : ℕ, ∀ α c D y : ℝ, 0 ≤ α → 0 < c → 0 < y → ∀ᶠ g₀ : ℝ in 𝓝[>] 0,
    ∀ (r : ℕ) (g : ℝ) (β : ℂ), (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D → 0 < β.re → (β.re*g^2)⁻¹ ≤ y →
      ∃ hr : radius l ρ μ M ≤ r,
        let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
        let A := fullSelectedGram W Y
        let j := fullSelectedSource W Y
        let L := allowance σ (y*K) r
        Integrated W Y O ∧ Matching W Y O ∧ RatioWords.Marginal A O M K ∧
          (∀ {J : Type} [Fintype J] [DecidableEq J] (loc : J ↪ Coordinate (l*m)),
            MayerSeries.All A O j β g loc K ∧
            Control (support π H r loc) r
              (fun q => Real.exp (2+8*(y*K))*ratioPrice A O j β g loc q) α L ∧
            Control (support π H r loc) r
              (fun q => Real.exp (2+8*(y*K))*
                RatioSupport.uniform π loc σ r D c M (absolute l ρ μ M) T q) α L ∧
            Bounds (support π H r loc) r (MayerSeries.charge A O j β g loc (y*K)) α L 1) ∧
          GeneratedRatios.Components A O j β g t (y*K) ∧
          GeneratedSeries.Series W.active A O j β g t (y*K) ∧
          Generated π H r W.active A O j β g t (y*K) α L

theorem stage (s : RatioSupport.Stage W Y ρ μ M T) (cmp : RatioWords.Comparison W Y ρ μ M)
    (v : GeneratedSeries.Stage W Y t ρ μ M) : Stage W Y t ρ μ M T := by
  unfold Stage
  intro K σ π H α c D y ha hc hy
  filter_upwards [s.2 H (α+1) c D (by positivity) hc,cmp c D hc,v c D y hc hy,
    band s.1 (y*K)] with g₀ e p w small
  intro r g β low hg hb hβ le
  obtain ⟨hr,i,x,_,b,u,z⟩ := w r g β low hg hb hβ le
  obtain ⟨_,_,_,cap,_⟩ := p r g β low hg hb
  obtain ⟨_,h⟩ := e r g β low hg hb
  have a := small r low
  refine ⟨hr,i,x,cap,?_,u,z,generated π ha (mul_pos hy cap.1) u z (D:=K) ?_⟩
  · intro J _ _ loc
    exact ⟨b loc,physical π loc a (h loc),common π loc a (h loc),charged π loc a (h loc) ha⟩
  intro J _ _ loc
  exact ⟨b loc,physical π loc a (h loc)⟩

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.Stage
#print axioms XuGap.RatioGas.stage

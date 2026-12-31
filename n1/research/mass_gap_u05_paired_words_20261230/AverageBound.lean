import PairedWords.AveragePiece

/-! Assemble the sixteen estimates. All supports, constants and thresholds here are for one fixed period and label. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}

theorem deviation_sum {I : Type} [Fintype I] (g : I → Test) (hz : ScalarRegular D i V)
    (μ : Fin 4) (N : ℕ) :
    deviation D i N μ V (∑ j, g j) = ∑ j, deviation D i N μ V (g j) := by
  simp_rw [← deviationMap_apply hz]
  rw [map_sum]

theorem OnGrid.average_bound (g : OnGrid D i μ)
    (hk : ScalarRegular D i V) (hz : ScalarRegular (resetScalar D z) i V)
    (hr : 0 < R) (hs : 8 * R < tr.side i)
    (hc : ∀ᶠ N in atTop, CellAverage D z i N V R)
    (hd : 0 < δ) (hf : Strict tr i μ δ D.G [(V,f)]) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ‖deviation (resetScalar D z) i N μ V f‖ ≤ C := by
  obtain ⟨F,hF,hp⟩ := split_half hs hf
  choose C hC using (fun s => g.uniform_piece hk (strict_mark.mp hf).1 hd hr (hp s))
  have hall : ∀ᶠ N in atTop, ∀ s, ∀ v : E4, inward s R v →
      ‖deviation D i N μ V (shiftT v (F s))‖ ≤ C s := eventually_all.mpr hC
  have hsmall : ∀ᶠ N in atTop, ‖delta tr μ N‖ ≤ min δ R / 4 := by
    have ht := (delta_limit tr μ).norm
    rw [norm_zero] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  refine ⟨∑ s, C s,?_⟩
  filter_upwards [hc,hall,hsmall] with N hN ha hn
  rw [← hF,deviation_sum F hz]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ =>
    average_piece hN hd hr hn (hp s) (ha s)))

theorem OnGrid.change_bound (g : OnGrid D i μ)
    (hk : ScalarRegular D i V) (hz : ScalarRegular (resetScalar D z) i V)
    (hr : 0 < R) (hs : 8 * R < tr.side i)
    (hc : ∀ᶠ N in atTop, CellAverage D z i N V R)
    (hd : 0 < δ) (hf : Strict tr i μ δ D.G [(V,f)]) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ‖changeOn D i N μ z (V,f)‖ ≤ C := by
  obtain ⟨C,hC⟩ := g.bounds δ hd [] _ strict_empty hf
  obtain ⟨B,hB⟩ := g.average_bound hk hz hr hs hc hd hf
  refine ⟨C+B,?_⟩
  filter_upwards [hC,hB] with N h₁ h₂
  rw [← dev_vacuum] at h₁
  have e : changeOn D i N μ z (V,f) =
      deviation D i N μ V f - deviation (resetScalar D z) i N μ V f := by
    simp only [changeOn,resetScalar,shiftM,deviation,sub_sub_sub_cancel_left]
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

#print axioms PairedWords.deviation_sum
#print axioms PairedWords.OnGrid.average_bound
#print axioms PairedWords.OnGrid.change_bound

end PairedWords
end

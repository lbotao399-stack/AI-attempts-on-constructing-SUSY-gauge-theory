
# Exact old fixed link plane to native PairedWords microscopic chart

Genuine matching issue for concrete two old current words in PR2368-actual-original-two-current-pair-start-history-mask-and-charge-source-dec31 and exact all-xy StartPair. Original ScheduleReflection §1 uses fixed old link plane q0=(k+1/2)a0 and all finer grids align by odd ratios. Native PairedWords.CenteredChart.delta tr μ N is normal μ(−a_N/2), not the fixed coarse link plane q0. Do not pretend these planes equal or impose symmetry at a different grid.

Choose q0=−a0/2, valid old plane; odd a0/a_N=2r_N+1 for actual original schedule, so δ_N−q0=r_N a_N (integer finest lattice move). Positive profiles f,g fixed compact strict half of continuum zero plane with margin and within torus lift, and all finite reflected/translated profiles stay strictly inside large fixed period for both shifts q0 and δ_N. At q0 take the exact original complete retained history and its same-law physical numerator A' and comparison heat numerator from complete positive-half conditional pullback. Lowest odd label scalar shift zero incl reflected label, and multi-label pair separated between halves, so every local scalar term zero. Original Translations §1 (3) microscopic equality of nonscalar starting words at any a_N ℤ⁴ translation applies to entire actual pair, thus A' = native rawMatrix with δ_N profiles exactly, not merely limiting. Native source pin LatticeMove.Smear.smear_translate, Move.raw_move/density_cfg/integral_cfg, Correlation.corr_translate. For this disjoint one-spinor pair physical plain and whole ordered contact read identical; odd means zero. If working through corr_translate, subtraction of actual mean zero by original parity ensures same native raw numerator after multiplying unique positive denominator. Direct raw_move works without normalization. R.ren must be actual uniform clover×one-spinor coefficient at each actual regulator as B1 source; no independent fit or field change.

Crucial: keep lower/retained/coarser histories at q0 (the actual common fitted grids and all tag/repair choices), DO NOT translate coarse grid by r_N a_N and claim unchanged finite histories. The native paired comparison Plane only needs a microscopic half Observable. After integrating the actual whole positive-half conditional pullback through q0 history, take its final microscopic polynomial and translate it by τ=LatticeMove.translate d_N, d_N(ν)=r_N if ν=μ−1 else0. New microscopic positive half is (δ_N, δ_N+d/2); each supported link stays inside with both endpoints; signed site move reindexes coordinates with AP seam, preserves physical gauge law, heat kernel, and actual filled CAR phase. The exact comparison numerator unchanged by this final microscopic change of variables. No new gauge sampling or alteration of lower fitted trajectory. Thus use A raw at δ_N, B retained at q0, and translated auxiliary Plane at δ_N, with exact equality of their respective physical/comparison raw numerators. The two error receivers now compare correct native matrices at finite N; δ_N→0 then actual fixed period RP (native CentreLimit handles profiles if necessary). This removes a genuine otherwise hidden chart mismatch.

Exact native all-AP and transport pins at refs/heads/dot-main:
* mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean spinSeam lines45–46 applies to every axis, shift line103 multiplies it, line210 explicit all-four AP. LatticeDag/Seam.seamSign (-1)^{sum wrap counts} for odd fields.
* lattice_moves_20261230/LatticeMove/Shift.lean translate, translate_sgn = product turnSign per axis, actual site coordinate roll with integer wraps; Move.conj_H, conj_majorana, density_cfg, integral_cfg, raw_move; Smear.latticeVec/vec_apply exact μ−1 coordinate convention, smear_translate/Correlations. Works for arbitrary integer moves, not only full half-period.
* mass_gap_u05_paired_words_20261230/MoveFrame.lean transported τ F, transport_filled, creation_at/removal_at/transported_letter; MoveHeat.lean initial_move/insertion_move/quantize_move/heat_move already proven for arbitrary Move τ exactly, signs square once in all mass/initial site pairs. With τ mapping old site to new, old coefficient function c(U_old) becomes c(τ.cfg U_new), which uses U_new at τ.site x; transported τ F old slots become signed F at τ.site x. heat(transported τ F)(wilsonH(τ.cfg U_new))=heat F(wilsonH U_new), gaugeDensity and Haar integral unchanged. This is exact both comparison boundary channels incl AP wrap. Reflection by translation conjugacy on physical lifted integer coordinates, original spin matrix commutes with common real site sign; old q0→δ_N by signed Move, no extra field parity factor. Native HighPlane/upWord/downWord handles remaining fixed centered chart to Lower canonical coordinates by HalfPeriod Move and same source. No equality of independent coarse masks.

Small native arithmetic/geometry source candidate:
```lean
import PairedWords.CenteredChart
import LatticeMove.Smear
noncomputable section
namespace PairedWords
open GoT LatticeGap LatticeMove
theorem actualOddPlaneShift (a a0 : ℝ) (r : ℕ)
    (h : a0 = ((2*r+1 : ℕ):ℝ)*a) :
    -a0/2+(r:ℝ)*a = -a/2 := by
  push_cast at h
  rw [h]
  ring
def actualOldPlaneMove (μ : Fin 4) (r : ℕ) : Fin 4 → ℤ :=
  fun ν => if ν=μ-1 then (r:ℤ) else 0
theorem actualOldPlaneVector (tr : Trajectory) (μ : Fin 4) (N : ℕ)
    (a0 : ℝ) (r : ℕ) (h : a0 = ((2*r+1 : ℕ):ℝ)*tr.a N) :
    normal μ (-a0/2) + latticeVec tr N (actualOldPlaneMove μ r) =
      delta tr μ N := by
  ext ν
  rw [Pi.add_apply,normal_apply,vec_apply,delta,normal_apply]
  by_cases e : μ=ν
  · subst ν
    simp [actualOldPlaneMove]
    exact actualOddPlaneShift (tr.a N) a0 r h
  · have hn : ν-1 ≠ μ-1 := by
      intro hh
      exact e (by simpa using hh.symm)
    simp [actualOldPlaneMove,e,hn]
end PairedWords
end
```
Source only; EuclideanSpace addition apply simp spelling may need change; use exact actual position/normal_apply and vec_apply. For arbitrary signed Move, field transport can be proved directly by expanding native PairedWords.field/spinor and MoveFrame.transported_letter, moving scalar τ.sgn through each two terms; existing MoveHeat.heat_move exact full eta/H/initial/mass factors. Native final translated complete conditional Observable coefficient/row registration still named source. No heavy replay or score.

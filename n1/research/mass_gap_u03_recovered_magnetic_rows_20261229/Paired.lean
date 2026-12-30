import Recovered.Columns

/-! Take the signed pair limit at the selected direction. No identity with a microscopic integral enters. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}

theorem pair_point (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960) (M : Source t z g k q) :
    ∃ y : ℝ, margin S ≤ y ∧ Tendsto (pairSeries M) atTop (𝓝 y) := by
  let i := selected t z q k
  let L := pairFrame t z q k
  obtain ⟨small,short,good⟩ := fits_budget (pairBand t z q k)
    (pair_band t z q k).1 t.pair.length M.paths M.mass
  obtain ⟨y,hy,lim⟩ := paired_limit p.p.le (p.loops _ U q) t.pair.terminal.timed q L.order
    M.normalized (probe_unit S.n 0 (3^p.j)) (probe_unit S.n Real.pi (3^p.j)) M.control
    small short good i.axes.left i.axes.right i.axes.un i.axes.vn
  let x := L.T.D.det * (bracket (S:=S) i.left i.right (3^p.j) + y)
  have t₀ : S.gauge ≤ Real.exp (g.logValue z U) :=
    Real.exp_le_exp.mpr (pair_log t z f q M.reserve)
  have u : S.reduced * (1/64) ≤ x.re := frame_product t z q k i hy
  refine ⟨Real.exp (g.logValue z U)*S.weight*x.re,?_,?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_right t₀ S.weight_pos.le)
      u (mul_nonneg S.reduced_pos.le (by norm_num))
      (mul_nonneg (S.gauge_pos.le.trans t₀) S.weight_pos.le)
  rw [← original_weight]
  exact ((Complex.continuous_re.tendsto x).comp lim).const_mul _

#print axioms XuGap.MagneticGrid.Recovered.pair_point

end XuGap.MagneticGrid.Recovered
end

import Recovered.Loss

/-! Every finite partial sum has the same lower bound, all the way down to the zeroth truncation. -/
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
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}

theorem empty_each (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960)
    (E : EmptyData t z g k h) (j : ℕ) : vacuumMargin S ≤ emptySeries E j :=
  mul_le_mul (Real.exp_le_exp.mpr (flat_log t z f h E.reserve))
    (vacuum_part_gap (flat_check t z h k) (flatFrame t z h k).order
      (E.control.trans t.empty.small) j)
    (half_pos (flat_volume_pos _)).le (Real.exp_pos _).le

theorem marked_each (M : Source t z g k q) (i : Direction t z q k) (j : ℕ) :
    S.reduced * (1/64) ≤
      (wordRead (pairFrame t z q k).T (fourColumns i.left i.right) (M.words.source j)).re := by
  let L := pairFrame t z q k
  obtain ⟨small,short,good⟩ := fits_budget (pairBand t z q k)
    (pair_band t z q k).1 t.pair.length M.paths M.mass
  have h₀ := i.axes.left
  have h₁ := i.axes.right
  have b := uniform_marked p.p.le (p.loops _ U q) t.pair.terminal.timed q L.order M.normalized
    (probe_unit S.n 0 (3^p.j)) (probe_unit S.n Real.pi (3^p.j)) M.control small short h₀
    (graph_partner _ h₀) h₁ (graph_partner _ h₁) i.axes.un ((fieldJ_norm _).trans i.axes.un)
    i.axes.vn ((fieldJ_norm _).trans i.axes.vn) j
  rw [creation_exact _ _ h₀.2 h₁.2] at b
  obtain ⟨y,o,v⟩ := signed_error (reading_sign L.T L.order) (by norm_num : (0:ℝ) ≤ 1/64)
    (b.trans (mul_le_mul_of_nonneg_left good (determinant_nonnegative L.order)))
  exact (frame_product t z q k i o).trans_eq (congrArg Complex.re v.symm)

theorem pair_each (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960) (M : Source t z g k q)
    (j : ℕ) : margin S ≤ pairSeries M j := by
  have v : S.gauge ≤ Real.exp (g.logValue z U) :=
    Real.exp_le_exp.mpr (pair_log t z f q M.reserve)
  unfold pairSeries compensated
  rw [original_weight]
  exact mul_le_mul (mul_le_mul_of_nonneg_right v S.weight_pos.le)
    (marked_each M (selected t z q k) j) (mul_nonneg S.reduced_pos.le (by norm_num))
    (mul_nonneg (S.gauge_pos.le.trans v) S.weight_pos.le)

theorem finite_limits (Y : Readings t z g k) :
    (∀ U, ∀ q : U ∈ region p S, ∀ j, margin S ≤ Y.marked U q j) ∧
    (∀ V, ∀ h : V ∈ ball S, ∀ j, vacuumMargin S ≤ Y.unmarked V h j) :=
  ⟨fun U q => pair_each Y.late (Y.source U q),fun V h => empty_each Y.late (Y.empty V h)⟩

#print axioms XuGap.MagneticGrid.Recovered.empty_each
#print axioms XuGap.MagneticGrid.Recovered.marked_each
#print axioms XuGap.MagneticGrid.Recovered.pair_each
#print axioms XuGap.MagneticGrid.Recovered.finite_limits

end XuGap.MagneticGrid.Recovered
end

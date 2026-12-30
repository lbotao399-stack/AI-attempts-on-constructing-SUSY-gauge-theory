import Recovered.Action

/-! The scalar and the Wilson factor are paid separately from every unbounded residual field. -/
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

def restBound (g : Law p.s S d) (U : Config S.n) := -g.B*bulk S ≤ g.rest U

theorem patch_log (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (g : Law p.s S d) (o : restBound g U) (j : goodChords U (radius p.s))
    (m : small U (radius p.s*(S.n:ℝ)⁻¹^2)) :
    -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ g.logValue z U := by
  have h := (uniform_field t z m).2.1
  have b := bulk_one t.pos
  have l := cost_arithmetic (zero_le_one.trans b) b (bulk_volume t.pos)
    (by positivity) g.cost (sq_nonneg _) d.hs.le g.bound (protected_gauge g.positive j).2.1
  rw [mul_assoc]
  exact l.trans (sub_le_sub (add_le_add le_rfl o) ((Complex.re_le_norm _).trans h))

theorem pair_log (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (o : restBound g U) :
    -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ g.logValue z U :=
  patch_log t z g o (magnetic_chords f q) ((magnetic_small q).raise
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))

theorem flat_log (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (o : restBound g V) :
    -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ g.logValue z V :=
  patch_log t z g o (flat_chords f h) ((vacuum_small (sq_nonneg _) h).raise
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

#print axioms XuGap.MagneticGrid.Recovered.restBound
#print axioms XuGap.MagneticGrid.Recovered.patch_log
#print axioms XuGap.MagneticGrid.Recovered.pair_log
#print axioms XuGap.MagneticGrid.Recovered.flat_log

end XuGap.MagneticGrid.Recovered
end

import CompactOrigin

/-!
# The canonical extension from finite energy to the smooth core

The original Point.poly bounds only finite-energy vectors. Use exactly
the extension in PointFamily.build when testing a boost on arbitrary
smooth vectors. It preserves every compact action and every energy block.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose
open Continuum (Point PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} (P : PointFamily m Λ)

theorem regular_twice (A : Point s) (x y : D) :
    A.regular.regular.form x y = A.regular.form x y := by
  refine tendsto_nhds_unique (A.regular.partial_limit x y) ((A.partial_limit x y).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [s.trunc_cut hn,s.trunc_cut hn]
  exact (A.regular_fixed (Nat.cast_nonneg n)
    (s.cut.core_fixed (Nat.cast_nonneg n) x) (s.cut.core_fixed (Nat.cast_nonneg n) y)).symm

def resolved : PointFamily m Λ where
  grade := P.grade
  motion := P.motion
  parity := P.parity
  dual := P.dual
  involutive := P.involutive
  parity_dual := P.parity_dual
  point a := (P.point a).regular
  conjugate a := Point.regular_dual (P.conjugate a)
  graded := P.grade_regular

theorem resolved_block (a : Λ) (e : ℝ) :
    ((resolved P).point a).block e = (P.point a).block e := (P.point a).regular_block e

theorem resolved_read (q : Charges g P.grade) (a : Λ) (f : hookTests.compact) :
    (resolved P).read g q.positive hookTests a f = P.read g q.positive hookTests a f := by
  apply Subtype.ext
  change ((resolved P).read g q.positive hookTests a f).act =
    (P.read g q.positive hookTests a f).act
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [weak_compact (P := resolved P) q,weak_compact (P := P) q]
  apply integral_congr_ae
  filter_upwards with t
  exact congrArg (fun c => (hookTests.val f t : ℂ) * c)
    (regular_twice (P.point a) (m.move t x) (m.move t y))

theorem resolved_local (q : Charges g P.grade) :
    (resolved P).Local g q.positive hookTests ↔ P.Local g q.positive hookTests := by
  unfold PointFamily.Local
  simp only [resolved_read P q]
  rfl

#print axioms XuGap.EnergyUnits.regular_twice
#print axioms XuGap.EnergyUnits.resolved_block
#print axioms XuGap.EnergyUnits.resolved_read
#print axioms XuGap.EnergyUnits.resolved_local
end EnergyUnits
end XuGap

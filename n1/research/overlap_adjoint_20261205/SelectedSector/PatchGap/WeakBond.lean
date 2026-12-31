import PatchGap.Scale
import PatchGap.Return

/-! The copied field is tested on the actual potential reads, in one fixed gauge. The measured error is relative to the exact signed flat predictor. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
open Filter Topology
open ActualU1GaugeAdmissionU01
variable (g : Site n → SU2)
variable {F C : ℕ} {δ : ℝ} {Q : Config n → SU2}

structure Predictor.WeakPatch (p : Predictor n S T J K I) (V : Config n) (g : Site n → SU2)
    (F C : ℕ) (δ : ℝ) : Prop where
  length : p.Length F C
  test : closeOn (gauge g V) p.links δ
  nn : 0 ≤ δ
  small : flipCost*δ ≤ 1
  inside : price (max F C)*δ < (p.b.estimate (max F C)).radius

theorem Predictor.ready (h : p.WeakPatch V g F C δ) : p.chart V g := by
  let z₀ : Coordinate n := ((p.start,0),0)
  have n := p.size _ z₀ h.length h.test h.nn h.small
  exact (p.b.estimate (max F C)).neighborhood _ (n.base.trans_lt h.inside)

theorem Predictor.estimate (h : p.WeakPatch V g F C δ) (c : Fin 3) :
    |p.read (gauge g V) c z - p.flat (spike c z)| ≤ (p.b.estimate (max F C)).c c*δ := by
  have m := p.size _ z h.length h.test h.nn h.small
  rw [← flat_read,read,read,origin]
  exact (p.b.estimate (max F C)).bound _ _ _ δ (m.base.trans_lt h.inside) m c

theorem Predictor.rotate (a : p.branch V Q) (h : p.WeakPatch V g F C δ) (x : Coordinate n) :
    (∑ i, rot ((g x.1.1)⁻¹*g p.start) x.2 i * rightRead Q V i z) =
      ∑ i, rot (g x.1.1) i x.2 * ∑ j, rot (g z.1.1) j z.2 * p.read (gauge g V) i (z.1,j) := by
  rw [expand_row g x p.start (fun i => rightRead Q V i z)]
  exact Finset.sum_congr rfl fun _ _ => congrArg _
    ((p.derivative V z g a (p.ready V g h)).2 _)

theorem Predictor.entries : PhysicalWindows.entries p.flat :=
  PhysicalWindows.entries.sum fun i => (((frame_entries p.l.site p.l.route p.l.w (p.b.left i)).sub
    (frame_entries p.l.site p.l.route p.l.w p.b.r)).add (signed_entries _ (p.conn i)) |>.sub
    ((frame_entries p.r.site p.r.route p.r.w (p.b.right i)).sub
      (frame_entries p.r.site p.r.route p.r.w p.b.s))).scale (p.b.w i)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.WeakPatch
#print axioms XuGap.PatchGap.Predictor.ready
#print axioms XuGap.PatchGap.Predictor.estimate
#print axioms XuGap.PatchGap.Predictor.rotate
#print axioms XuGap.PatchGap.Predictor.entries

import FrozenLog.Plateau
import FrozenLog.Array
import AxialCopies.Support

/-! Only the potential frozen reads of each retained parent need the original chord estimate. Unused frozen values need no chart hypothesis. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

open PhysicalWindows (Coordinate activeSet)
open AxialCopies (copied center)
open HeldChart (speed left)
open WickJets (priced)
variable {l m N : ℕ} [NeZero l] [NeZero m]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c t D : ℝ} (p : Profile) (U : Config (l*m)) (V : Config m)
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ))

open PhysicalWindows (held keep parents)
open PatchGap (potential rows)
variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {live fixed : Finset (Link (l*m))}

def trueLog (w : E) (j : Coordinate (l*m)) :=
  logarithm (fundamental (U j.1 * (copied l (center l) (left L V t w) j.1)⁻¹)) j.2

theorem on_read (hc : 0 < c) (ht : 0 < t) (s : t ≤ delay c) (hd : 0 ≤ D) (w : ceiling D ≤ c)
    (j : Coordinate (l*m)) (h : chord (U j.1*(copied l (center l) V j.1)⁻¹) ≤ D*t) :
    (fun x => offset p U V L c t x j) =ᶠ[𝓝 0]
      (fun x => trueLog (t := t) U V L x j) := by
  have u : Continuous (fun x => (U j.1,copied l (center l) (left L V t x) j.1)) :=
    continuous_const.prodMk (AxialCopies.continuous L V _)
  have a := u.tendsto 0
  rw [HeldChart.left_center] at a
  filter_upwards [a.eventually (germ p hc ht s hd w h)] with x hx
  exact congrFun hx j.2

theorem agree (hc : 0 < c) (ht : 0 < t) (s : t ≤ delay c) (hd : 0 ≤ D) (w : ceiling D ≤ c)
    (a : AxialCopies.Geometry H l m S T J K I) (d : AxialCopies.Terms H l m)
    (h : ∀ i ∈ parents live (potential a.read), ∀ e ∈ potential a.read i, e ∈ fixed →
      chord (U e*(copied l (center l) V e)⁻¹) ≤ D*t) :
    (keep live (potential a.read) (held fixed (offset p U V L c t 0)
      (rows (AxialCopies.entries a d V)))).f =
    (keep live (potential a.read) (held fixed (trueLog (t := t) U V L 0)
      (rows (AxialCopies.entries a d V)))).f := by
  funext i
  simp only [keep,held]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases z : j.1 ∈ potential a.read i
  · exact congrArg (_ * ·) (on_read p U V L hc ht s hd w j
      (h i i.property _ z (Finset.mem_product.mp hj).1)).self_of_nhds
  rw [AxialCopies.possible a d V i j z,zero_mul,zero_mul]

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.trueLog
#print axioms XuGap.FrozenLog.on_read
#print axioms XuGap.FrozenLog.agree

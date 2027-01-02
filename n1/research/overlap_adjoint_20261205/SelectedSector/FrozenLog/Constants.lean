import FrozenLog.Agreement
import AxialCopies.Parents

/-! Use the actual coefficients along the motion, including an arbitrary moving collection of scalar factors. Equality of the constants holds as a germ of the entire selected array. -/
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

theorem agreement (hc : 0 < c) (ht : 0 < t) (s : t ≤ delay c) (hd : 0 ≤ D) (w : ceiling D ≤ c)
    (a : AxialCopies.Geometry H l m S T J K I) (d : E → AxialCopies.Terms H l m)
    (h : ∀ i ∈ parents live (potential a.read), ∀ e ∈ potential a.read i, e ∈ fixed →
      chord (U e*(copied l (center l) V e)⁻¹) ≤ D*t) :
    (fun x => (keep live (potential a.read) (held fixed (offset p U V L c t x)
      (rows (AxialCopies.entries a (d x) (left L V t x))))).f) =ᶠ[𝓝 0]
    (fun x => (keep live (potential a.read) (held fixed (trueLog (t := t) U V L x)
      (rows (AxialCopies.entries a (d x) (left L V t x))))).f) := by
  classical
  have k : ∀ᶠ x in 𝓝 (0:E), ∀ j : Coordinate (l*m),
      chord (U j.1*(copied l (center l) V j.1)⁻¹) ≤ D*t →
      offset p U V L c t x j = trueLog (t := t) U V L x j := by
    refine eventually_all.mpr fun j => ?_
    by_cases b : chord (U j.1*(copied l (center l) V j.1)⁻¹) ≤ D*t
    · filter_upwards [on_read p U V L hc ht s hd w j b] with x hx
      exact fun _ => hx
    exact Eventually.of_forall fun _ q => (b q).elim
  filter_upwards [k] with x hx
  funext i
  simp only [keep,held]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases z : j.1 ∈ potential a.read i
  · rw [hx j (h i i.property _ z (Finset.mem_product.mp hj).1)]
  rw [AxialCopies.possible a _ _ i j z,zero_mul,zero_mul]

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.agreement

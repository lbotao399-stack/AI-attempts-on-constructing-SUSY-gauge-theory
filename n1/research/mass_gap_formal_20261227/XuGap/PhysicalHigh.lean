import XuGap.DottedPoints
import XuGap.MeasuredMotion

/-!
# The high-spin term as a derivative on the physical chart

The descriptions of the timelike projector agree on every Borel
event. The two compressed translations need only agree at positive
cutoff, before the derivative is tested.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {u z : WeylPair} {c : ℝ}
    {χ : CompactTransfer} {R S : ℝ}

omit [CompleteSpace H] in
theorem JointSpectrum.same_interior (J : JointSpectrum H) : J.interior = J.interiorCut := rfl

theorem ContinuumSector.same_shift (Z : ContinuumSector J Λ ι)
    (hc : 0 < c) (x : Momentum) (D : H →L[ℂ] H) :
    Z.shell.shift c x D = J.fullShift c x D := by
  rw [Z.shift_act,J.fullShift_apply hc.le,max_eq_left hc.le]

variable {A : ℝ → H →L[ℂ] H} (r : HighPoints J (Z.fields.vacuum : H) A)

def HighPoints.chart (i : Fin r.n) :
    OddShellFamily J.interior (Z.fields.vacuum : H) (r.j i) (r.L i)
      (fun e x => Z.shell.shift e x (r.A i e)) := by
  exact (r.point i).replace (fun _ he _ x => (Z.same_shift he x _).symm)

include r in
theorem HighPoints.chart_cost (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S (7/2) (5/2)
      (Z.shell.read χ.test (fun e => J.rayAct u e (A e))) := by
  let B (i : Fin r.n) (e : ℝ) (x : Momentum) :=
    J.rayAct u e (Z.shell.shift e x (r.A i e))
  have k (i : Fin r.n) (e : ℝ) (_ : 0 < e) (_ : e ≤ 1) : RegularBand (B i e) :=
    (Z.shell.regular e (r.A i e)).post _
  have a (i : Fin r.n) := (r.chart i).high p (r.weight i) (k i)
    (fun _ he _ => Z.shift_null he u (r.A i _)) S
  apply (ShellEstimate.finite_sum a r.c).congr
  intro e he hu s _ _
  rw [ShellTranslations.read_band,r.value e he hu]
  simp only [map_sum,map_smul,ShellTranslations.bandRead_apply,B]
  simp only [JointSpectrum.rayAct,Z.shift_charge ((Z.ray_family u).scale descentPhase) he]

#print axioms XuGap.JointSpectrum.same_interior
#print axioms XuGap.ContinuumSector.same_shift
#print axioms XuGap.HighPoints.chart_cost

end XuGap

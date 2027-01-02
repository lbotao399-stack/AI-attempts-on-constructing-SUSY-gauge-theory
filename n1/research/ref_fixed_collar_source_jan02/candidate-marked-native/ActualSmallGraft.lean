import YM.CF.Skye.Hark
import NativeMarkedEnvelopeAt
set_option autoImplicit false
noncomputable section
namespace YM.CF.Skye
open Function Filter Metric Lattice Wilson Laurent Finset Cube SU Fock Lat Spire Scroll MeasureTheory Mesa ProbabilityTheory Peaks Drapes Rush Precision Tree Push.SectorMeasure Next.SectorChange Tulip
open scoped Topology Matrix Matrix.Norms.L2Operator
variable {n m : Side} (G : Ratio n m) (F : Forest (ratio G)) (q : Chi) (d : ℝ)

/-- The actual linkwise compact graft repair is EXACTLY identity on
each link where its selected fold gauge and replica satisfy the
native knitHere radius. No approximation to another lattice family. -/
lemma portU_here (W : Pane m) (V : Pane n) (hd : 0<d) (hD : d<firstRadius group)
    (i : Guy (N:=m))
    (h : ∃ a:group.Color, ‖a‖≤d ∧
      gauge (F.foldAt W) W i=group.lieExp a*Precision.replica (ratio G) V i) :
    portU G F q d W V i = gauge (F.foldAt W) W i := by
  unfold portU
  exact knitHere q d _ _ hd hD h

/-- On the actual complete small conditional event the entire repaired
fine graft equals the ORIGINAL fine field, so the native proxyZ
relative reference is exactly the incoming pure occupied reference.
This theorem is pointwise only on the explicit actual knit event. -/
theorem seine_here (W : Pane m) (V : Pane n) (hd : 0<d) (hD : d<firstRadius group)
    (h : ∀ i : Guy (N:=m),∃ a:group.Color, ‖a‖≤d ∧
      gauge (F.foldAt W) W i=group.lieExp a*Precision.replica (ratio G) V i) :
    seine G F q d W V=W := by
  have he : portU G F q d W V=gauge (F.foldAt W) W := funext fun i=>portU_here G F q d W V hd hD i (h i)
  rw [seine,he,gauge_sq,inv_mul_cancel,gauge_one]

/-- The same exact statement linkwise, with potential changes outside
its local event. It is not a bound on global normalized states. -/
lemma seine_here_on (W : Pane m) (V : Pane n) (hd : 0<d) (hD : d<firstRadius group)
    (X : Finset (Guy (N:=m)))
    (h : ∀ i∈X,∃ a:group.Color, ‖a‖≤d ∧
      gauge (F.foldAt W) W i=group.lieExp a*Precision.replica (ratio G) V i) :
    ∀ i∈X,seine G F q d W V i=W i := by
  intro ⟨x,i⟩ hx
  unfold seine Lattice.gauge
  rw [portU_here G F q d W V hd hD (x,i) (h _ hx)]
  simp [Lattice.gauge,mul_assoc]

end YM.CF.Skye

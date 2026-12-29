import D4Bridge.SupportedGap

/-! The heated original ordered words and the coherent physical corners have the same limiting form after subtracting the point term. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

variable {d r k m : ℕ} {a b : V} {t : ℝ}
attribute [local instance] sphere_compact angularHilbert_finite poleAngles_compact

def fullDifference (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) (u v : H) (j : ℕ) : ℂ :=
  fullLineObservation C (half_distinct hω) a b t (J.buffered u) (J.buffered v) j -
    C.point p (J.buffered u) (J.buffered v)

def fullCorners (C : MultipletChart Z F) (ω : UnitSphere₃)
    (a b p : V) (t : ℝ) : ℝ → H →L[ℂ] H :=
  chartPair C (Real.exp (-t) • halfSite ω) (Real.exp (-t) • -halfSite ω) a b - C.full p

theorem full_difference_read (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) :
    bufferReading J (fullCorners C ω a b p t) (fullDifference C hω a b p t) := by
  obtain ⟨coh,A,h⟩ := chart_buffer C (split_sites hω t) a b
  have h₁ : bufferReading J
      (chartPair C (Real.exp (-t) • halfSite ω) (Real.exp (-t) • -halfSite ω) a b)
      (fun u v => fullLineObservation C (half_distinct hω) a b t
        (J.buffered u) (J.buffered v)) := by
    refine ⟨coh,A,fun u v => ⟨?_,(h u v).2⟩⟩
    obtain ⟨h₁,h₂⟩ := full_line_read_limits C (half_distinct hω) a b t
      (J.buffered u) (J.buffered v)
    exact (tendsto_nhds_unique h₂ (h u v).2) ▸ h₁
  exact h₁.minus (point_reading C p)

#print axioms XuGap.NativeSchwartz.fullDifference
#print axioms XuGap.NativeSchwartz.fullCorners
#print axioms XuGap.NativeSchwartz.full_difference_read
end XuGap.NativeSchwartz

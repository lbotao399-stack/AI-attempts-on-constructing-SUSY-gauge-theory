import XuGap.ClockAverage
import XuGap.TableField
import XuGap.BandSmearing

/-!
# Realizing the frequency and derivative properties of both fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

abbrev SliceTable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ℕ → ℕ → ℝ → H →L[ℂ] H

structure SliceOrbit (S : JointSpectrum H) (e : GapScale) (U : SliceTable H) (m : ℕ)
    (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ j k t, ‖U j k t‖ ≤ C * (1+(j:ℝ)+k)^m
  left : ∀ j k t, (S.rescale e).resolution.band j * U j k t = U j k t
  orbit : ∀ j k t, U j k t =
    clockMotion S (scaledClock e j) (scaledClock e k) (U j k 0) t

variable {S} [CompleteSpace H] {e : GapScale} {U : SliceTable H} {C : ℝ} {m : ℕ}
  (h : SliceOrbit S e U m C)

def SliceOrbit.table (h : SliceOrbit S e U m C) : IntervalTable (S.rescale e).resolution m C where
  nonneg := h.nonneg
  flow j := (scaledClock e j).generator S
  unit j := (scaledClock e j).unit S
  block := U
  point := h.bound
  left := h.left
  cont j k := (funext (h.orbit j k)).symm ▸
    clockMotion_cont S (scaledClock e j) (scaledClock e k) (U j k 0)
  derivative j k t := by
    have hv := clockMotion_derivative S (scaledClock e j) (scaledClock e k) (U j k 0) t
    rw [← funext (h.orbit j k)] at hv
    exact hv

def SliceOrbit.field (h : SliceOrbit S e U m C) : TimeField (S.rescaledPieces e) m C :=
  h.table.timeField (S.same_domain e).symm (fun _ _ => rfl)

include h in
theorem SliceOrbit.spectrum : h.field.Spectral :=
  ⟨fun j => (scaledClock e j).interval S,h.orbit⟩

def sliceMean (U : SliceTable H) (f : TimeTest) (j k : ℕ) (t : ℝ) : H →L[ℂ] H :=
  ∫ s, f s • U j k (s+t)

include h in
theorem SliceOrbit.integrable (f : TimeTest) (j k : ℕ) (t : ℝ) :
    Integrable (fun s => f s • U j k (s+t)) :=
  smear_integrable volume f (U := fun s => U j k (s+t))
    ((h.table.cont j k).comp (continuous_id.add continuous_const)) (fun _ => h.bound _ _ _)

variable {r : ℝ} (u : ShortSeed r)

include h in
theorem SliceOrbit.mean : SliceOrbit S e (sliceMean U u.f) m C where
  nonneg := h.nonneg
  bound j k t := by
    have hb := convolution_L1 volume u.f u.f.integrable (fun a => h.bound j k (a+t))
    rw [u.norm,one_mul] at hb
    exact hb
  left j k t := by
    let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) ((S.rescale e).resolution.band j)
    change L (sliceMean U u.f j k t) = _
    rw [sliceMean,← L.integral_comp_comm (h.integrable u.f j k t)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    exact congrArg (u.f x • ·) (h.left _ _ _)
  orbit j k t := by
    rw [← clockOperator_apply,sliceMean,sliceMean,← ContinuousLinearMap.integral_comp_comm _
      (h.integrable u.f j k 0)]
    apply integral_congr_ae
    filter_upwards with x
    rw [add_zero,map_smul,clockOperator_apply,h.orbit j k (x+t),clockMotion_add,
      ← h.orbit j k x]

include h in
theorem SliceOrbit.average : TimeAverageOf (h.mean u).field h.field u.f :=
  ⟨u.mass,rfl,fun _ _ _ => rfl⟩

variable (S) (b : ContDiffBump (0:Spatial)) (e) {D : ℝ → H →L[ℂ] H}

theorem spatialOrbit (w : FieldGrowth D 5 C m) :
    SliceOrbit S e (spatialAverage S D b e) (5+m) (fifthConstant C m) where
  nonneg := fifthConstant_nonneg w.constant m
  bound := w.spatial_point S b e
  left := spatialAverage_left S D b e
  orbit := spatialAverage_motion S D b e

#print axioms XuGap.SliceOrbit.spectrum
#print axioms XuGap.SliceOrbit.integrable
#print axioms XuGap.SliceOrbit.mean
#print axioms XuGap.SliceOrbit.average
#print axioms XuGap.spatialOrbit

end XuGap

import XuGap.BandSmearing
import XuGap.ClockAverage
import XuGap.ClockLimit
import XuGap.RescaledDomain
import XuGap.TableField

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

variable {r : ℝ} (u : ShortSeed r)

variable (S) (b : ContDiffBump (0:Spatial)) (e) {D : ℝ → H →L[ℂ] H}

end XuGap

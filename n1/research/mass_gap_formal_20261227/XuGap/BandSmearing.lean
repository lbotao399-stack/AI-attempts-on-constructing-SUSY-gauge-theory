import XuGap.ShortSeed

/-!
# Change of the point constants in an interval resolution

A field in the scaled coordinates need only be individually polynomially
bounded. We re-estimate the orbit and its compact average from the point
compressions, without passing their original estimates to the limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup D] [Module ℂ D] {R : EnergyPieces D H} {m n : ℕ} {C K : ℝ}

def TimeField.withBound (A : TimeField R m C) (hk : 0 ≤ K)
    (h : ∀ j k t, ‖A.block j k t‖ ≤ K * (1+(j:ℝ)+k)^n) : TimeField R n K where
  nonneg := hk
  smear := A.smear
  flow := A.flow
  unit := A.unit
  block := A.block
  cont := A.cont
  point := h
  derivative := A.derivative
  resolve := A.resolve

variable {A B : TimeField R m C} {r : ℝ} {u : ShortSeed r}

theorem TimeAverageOf.rebound (h : TimeAverageOf A B u.f)
    (p : ∀ j k t, ‖B.block j k t‖ ≤ K * (1+(j:ℝ)+k)^n) (j k : ℕ) (t : ℝ) :
    ‖A.block j k t‖ ≤ K * (1+(j:ℝ)+k)^n := by
  rw [h.translate]
  have hu := convolution_L1 volume u.f u.f.integrable (fun a => p j k (a+t))
  rw [u.norm,one_mul] at hu
  exact hu

variable [CompleteSpace H]

theorem TimeAverageOf.output {P : H →L[ℂ] H} {f : TimeTest}
    (h : TimeAverageOf A B f) (hb : B.OutputBand P) : A.OutputBand P := by
  intro j t
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) P
  have hi : Integrable (fun a => f a • B.block j 0 (a+t)) :=
    smear_integrable volume f ((B.cont j 0).comp (continuous_id.add continuous_const))
      (U := fun a => B.block j 0 (a+t)) (fun a => B.point j 0 (a+t))
  rw [h.translate]
  change L (∫ a, f a • B.block j 0 (a+t)) = _
  rw [← L.integral_comp_comm hi]
  simp only [map_smul]
  change (∫ a, f a • (P * B.block j 0 (a+t))) = _
  simp_rw [hb j]
  by_cases hz : j = 0 <;> simp [hz,h.translate]

variable {ι : Type*} {S : JointSpectrum H}
  {F : ContinuumFields S.resolution ι} {a : ι} {X : ℝ → H →L[ℂ] H}
  {b : ContDiffBump (0:Spatial)} {e : GapScale}

def JointSpectrum.lowInput (S : JointSpectrum H) (e : GapScale) (v : H) :
    S.resolution.smooth := ⟨S.cut e v,S.cut_smooth e v⟩

/-- Unscaled estimates and the exact block identities of the same smear.

The initial time fields may have unrelated estimates at every scale.
The last identity is the output interval component of the field
smeared on spacetime with the explicit rescaled test. -/
structure BandSmearing (S : JointSpectrum H) (F : ContinuumFields S.resolution ι)
    (a : ι) (X : ℝ → H →L[ℂ] H) (b : ContDiffBump (0:Spatial))
    {r : ℝ} (u : ShortSeed r) (e : GapScale) where
  pieces : EnergyPieces S.resolution.smooth H
  resolve : ∀ v : S.resolution.smooth, Tendsto (fun n =>
    ∑ j ∈ Finset.range n, pieces.piece j v) atTop (𝓝 (v:H))
  degree : ℕ
  constant : ℝ
  point : TimeField pieces degree constant
  averaged : TimeField pieces degree constant
  spatial : ∀ j k t, point.block j k t = spatialAverage S X b e j k t
  mean : TimeAverageOf averaged point u.f
  spectrum : averaged.Spectral
  component : ∀ j t v, pieces.piece j
    ((F.smear a (scaledTest e b u.f u.support t)).act (S.lowInput e v)) =
      averaged.block j 0 t v

variable (A : BandSmearing S F a X b u e) (w : FieldGrowth X 5 C m)

include w in
theorem BandSmearing.bound (j k : ℕ) (t : ℝ) :
    ‖A.point.block j k t‖ ≤ fifthConstant C m * (1+(j:ℝ)+k)^(5+m) := by
  rw [A.spatial]
  exact FieldGrowth.spatial_point S b w e j k t

def BandSmearing.left (w : FieldGrowth X 5 C m) :
    TimeField A.pieces (5+m) (fifthConstant C m) :=
  A.point.withBound (fifthConstant_nonneg w.constant m) (A.bound w)

def BandSmearing.right (w : FieldGrowth X 5 C m) :
    TimeField A.pieces (5+m) (fifthConstant C m) :=
  A.averaged.withBound (fifthConstant_nonneg w.constant m) (A.mean.rebound (A.bound w))

theorem BandSmearing.average (w : FieldGrowth X 5 C m) :
    TimeAverageOf (A.right w) (A.left w) u.f :=
  ⟨A.mean.mass,A.mean.flow,A.mean.translate⟩

theorem BandSmearing.unit (w : FieldGrowth X 5 C m) :
    (A.right w).OutputBand (S.cut e) := by
  apply (A.average w).output
  intro j t
  change S.cut e * A.point.block j 0 t = if j = 0 then A.point.block 0 0 t else 0
  rw [A.spatial,A.spatial]
  exact spatialAverage_band S b e j t

#print axioms XuGap.TimeAverageOf.rebound
#print axioms XuGap.TimeAverageOf.output
#print axioms XuGap.BandSmearing.bound
#print axioms XuGap.BandSmearing.average
#print axioms XuGap.BandSmearing.unit

end XuGap

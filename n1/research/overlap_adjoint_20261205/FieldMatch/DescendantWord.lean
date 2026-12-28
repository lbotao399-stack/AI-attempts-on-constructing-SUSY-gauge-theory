import AngularTruncation

/-!
# One odd angular word on all external energies

The directional Wilson coefficients, their local fields and the
separated product are independent of the test and of the cutoff.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F} {d : ℝ}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {y : WeylPair} {i : Fin 2}

structure DescendantWord (C : MultipletChart Z₀ F) (φ : V) (l : Y →ₗ[ℂ] V)
    (y : WeylPair) (i : Fin 2) where
  n : ℕ
  v : Fin n → Y
  odd : ∀ j, SingleParity F true (l (v j))
  c : Fin n → ℝ → Momentum → ℂ
  coeff : ∀ᶠ t in atTop, ∀ j, Integrable (c j t) direction_law
  wilson : ∀ d : ℝ, 0 ≤ d → angular_error (angular_mixed C (F.polarA y i y) φ d) c
    (fun j => C.full (l (v j)) d)

theorem odd_eval (C : MultipletChart Z₀ F) (l : Y →ₗ[ℂ] V) (j : BandTest H)
    {v : Y} (h : SingleParity F true (l v)) :
    band_eval C l j v = j.probe true (C.full (l v) j.d) := by
  change j.probe false (C.part false j.d (l v)) + j.probe true (C.part true j.d (l v)) = _
  have z : C.part false j.d (l v) = 0 := C.absent h j.d
  rw [z,map_zero,zero_add,C.single h]

variable (D : DescendantWord C φ l y i) (faith : band_separation C l)

def DescendantWord.mean (D : DescendantWord C φ l y i) (k : Fin D.n) (t : ℝ) :=
  ∫ a, D.c k t a ∂direction_law

theorem DescendantWord.estimates (hd : 0 ≤ d) :
    (∀ᶠ t in atTop, Integrable (angular_mixed C (F.polarA y i y) φ d t) direction_law) ∧
    Tendsto (fun t => descendant_mean C φ y i d t -
      ∑ k, D.mean k t • C.full (l (D.v k)) d) atTop (𝓝 0) :=
  angular_truncation (angular_mixed C (F.polarA y i y) φ d) D.c
    (fun k => C.full (l (D.v k)) d) (mixed_measurable C _ _ d) D.coeff (D.wilson d hd)

def DescendantWord.word (D : DescendantWord C φ l y i) (faith : band_separation C l) :
    AngularWord (band_tests C l faith) Unit where
  n := D.n
  c := D.mean
  field _ := D.v
  test _ j t := j.probe true (descendant_mean C φ y i j.d t)
  rem _ j := by
    have h := (j.probe true).continuous.continuousAt.tendsto.comp (D.estimates j.nonneg).2
    rw [map_zero] at h
    apply h.congr'
    filter_upwards with t
    have e (k : Fin D.n) :
        (band_tests C l faith).eval j (D.v k) = j.probe true (C.full (l (D.v k)) j.d) :=
      odd_eval C l j (D.odd k)
    simp only [Function.comp_apply,map_sub,map_sum,map_smul,e]

theorem DescendantWord.operator_part (fp : FinitePart) (hd : 0 ≤ d) :
    fp.HasValue (descendant_mean C φ y i d) (C.full (l ((D.word faith).part fp ())) d) := by
  intro f
  rw [← both_eval C l hd f]
  exact AngularWord.test_part fp (D.word faith) () (BandTest.both hd f)

#print axioms XuGap.EnergyUnits.odd_eval
#print axioms XuGap.EnergyUnits.DescendantWord.estimates
#print axioms XuGap.EnergyUnits.DescendantWord.operator_part
end EnergyUnits
end XuGap

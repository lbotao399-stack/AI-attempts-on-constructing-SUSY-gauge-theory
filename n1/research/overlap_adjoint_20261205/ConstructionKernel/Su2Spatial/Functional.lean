import Su2Spatial.Uniform

/-! The same subsequence handles the adjoint and the restriction to
the gauge-invariant algebra. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 180000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem commonWords.normalized (hr : commonWords r m) (hm : 0 < m) :
    spatialRead r m 1 = 1 := by
  apply tendsto_nhds_unique (hr.converges (localTest.unit (b:=0)))
  simp only [Pi.one_apply,fun j => test_empty (r j) hm]
  exact tendsto_const_nhds

theorem commonWords.linear (hr : commonWords r m) (h : localTest b P) (g : localTest d Q)
    (z w : ℂ) : spatialRead r m (z • P + w • Q) = z * spatialRead r m P + w * spatialRead r m Q := by
  have hu := (h.mono (le_max_left b d)).smul z
  have hv := (g.mono (le_max_right b d)).smul w
  apply tendsto_nhds_unique (hr.converges (hu.add hv))
  apply (((hr.converges h).const_mul z).add ((hr.converges g).const_mul w)).congr
  intro j
  rw [Pi.add_apply,test_add m _ (hu.finite _ m) (hv.finite _ m),Pi.smul_apply,Pi.smul_apply,
    test_linear,test_linear]

theorem commonWords.translated (hr : commonWords r m) (h : localTest b P)
    {y : CoverSite} (hy : inCube d y) :
    spatialRead r m (fun s => moveSource s (Torus.translate y) (P s)) = spatialRead r m P := by
  apply tendsto_nhds_unique (hr.converges (h.translate hy))
  exact (hr.converges h).congr fun _ => (move_integral _ _ _ _).symm

theorem commonWords.adjoint (hr : commonWords r m) (h : localTest b P) :
    spatialRead r m (fun s => reflected s (P s)) = star (spatialRead r m P) := by
  apply tendsto_nhds_unique (hr.converges h.reflection)
  exact (hr.converges h).star.congr fun _ => (reflection_integral _ _ _).symm

theorem commonWords.pair (hr : commonWords r m) (h : localTest b P) (g : localTest d Q) :
    Tendsto (fun j => timePair (r j) m (P (r j)) (Q (r j))) atTop (𝓝 (spatialPair r m P Q)) := by
  have H := ((h.mono (le_max_left b d)).reflection).mul (g.mono (le_max_right b d))
  have hh : localTest (max b d) (fun s => reflected s (P s) * Q s) := H
  unfold spatialPair timePair
  exact hr.converges (b:=max b d) (P:=fun s => reflected s (P s) * Q s) hh

theorem commonWords.hermitian (hr : commonWords r m) (h : localTest b P) (g : localTest d Q) :
    spatialPair r m P Q = star (spatialPair r m Q P) := by
  apply tendsto_nhds_unique (hr.pair h g)
  exact (hr.pair g h).star.congr fun _ => (pairing_adjoint _ _ _ _).symm

theorem commonWords.defect (hr : commonWords r m) (h : localTest b P) :
    Tendsto (fun j => max 0 (-(timePair (r j) m (P (r j)) (P (r j))).re))
      atTop (𝓝 (max 0 (-(spatialPair r m P P).re))) :=
  tendsto_const_nhds.max (Complex.continuous_re.continuousAt.tendsto.comp (hr.pair h h)).neg

theorem commonWords.lower (hr : commonWords r m) (h : localTest b P) {e : ℝ}
    (he : ∀ᶠ j in atTop, -e ≤ (timePair (r j) m (P (r j)) (P (r j))).re) :
    -e ≤ (spatialPair r m P P).re :=
  ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hr.pair h h)) he

end Thermal.Su2Construction
end

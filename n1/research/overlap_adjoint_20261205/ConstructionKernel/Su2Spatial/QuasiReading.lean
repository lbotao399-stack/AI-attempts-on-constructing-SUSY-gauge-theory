import Su2Spatial.Extension

/-! Reflection, odd ordering, translations and the actual normalized coefficient functionals all use the same two subsequences on the enlarged algebra. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem commonThermal.qlinear (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) (g : quasilocal m Q) (z w : ℂ) :
    zeroTemperature R m (z • P + w • Q) = z * zeroTemperature R m P + w * zeroTemperature R m Q := by
  letI := nested_nontrivial
  have hz := h.smul z
  have hw := g.smul w
  apply tendsto_nhds_unique (hc.extendedJoint hs hm hu (hz.add hw))
  apply (((hc.extendedJoint hs hm hu h).const_mul z).add
    ((hc.extendedJoint hs hm hu g).const_mul w)).congr
  intro j
  rw [Pi.add_apply,test_add m _ ((hz hs.nested).finite _) ((hw hs.nested).finite _),
    Pi.smul_apply,Pi.smul_apply,test_linear,test_linear]

theorem commonThermal.qtranslate (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) (y : CoverSite) :
    zeroTemperature R m (fun s => moveSource s (Torus.translate y) (P s)) =
    zeroTemperature R m P := by
  letI := nested_nontrivial
  apply tendsto_nhds_unique (hc.extendedJoint hs hm hu (h.translate y))
  exact (hc.extendedJoint hs hm hu h).congr fun _ => (move_integral _ _ _ _).symm

theorem commonThermal.qadjoint (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) :
    zeroTemperature R m (fun s => reflected s (P s)) = star (zeroTemperature R m P) := by
  letI := nested_nontrivial
  apply tendsto_nhds_unique (hc.extendedJoint hs hm hu h.reflect)
  exact (hc.extendedJoint hs hm hu h).star.congr fun _ => (reflection_integral _ _ _).symm

theorem commonThermal.qpair (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) (g : quasilocal m Q) :
    Tendsto (fun t => spatialPair (R t) m P Q) atTop (𝓝 (zeroPair R m P Q)) ∧
    Tendsto (fun p : ℕ × ℕ => timePair (R p.1 p.2) m (P (R p.1 p.2)) (Q (R p.1 p.2)))
      (atTop.curry atTop) (𝓝 (zeroPair R m P Q)) ∧
    zeroPair R m P Q = star (zeroPair R m Q P) := by
  letI := nested_nontrivial
  have h1 : Tendsto (fun t => spatialPair (R t) m P Q) atTop (𝓝 (zeroPair R m P Q)) :=
    hc.extended hs hm hu (P:=fun s => reflected s (P s) * Q s) (h.reflect.mul g)
  have h2 : Tendsto (fun p : ℕ × ℕ => timePair (R p.1 p.2) m (P (R p.1 p.2)) (Q (R p.1 p.2)))
      (atTop.curry atTop) (𝓝 (zeroPair R m P Q)) :=
    hc.extendedJoint hs hm hu (P:=fun s => reflected s (P s) * Q s) (h.reflect.mul g)
  have h3 : Tendsto (fun p : ℕ × ℕ => timePair (R p.1 p.2) m (Q (R p.1 p.2)) (P (R p.1 p.2)))
      (atTop.curry atTop) (𝓝 (zeroPair R m Q P)) :=
    hc.extendedJoint hs hm hu (P:=fun s => reflected s (Q s) * P s) (g.reflect.mul h)
  refine ⟨h1,h2,tendsto_nhds_unique h2 (h3.star.congr ?_)⟩
  exact fun j => (pairing_adjoint (R j.1 j.2) m (P (R j.1 j.2)) (Q (R j.1 j.2))).symm

theorem commonThermal.qdefect (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) :
    Tendsto (fun p : ℕ × ℕ => max 0 (-(timePair (R p.1 p.2) m
      (P (R p.1 p.2)) (P (R p.1 p.2))).re)) (atTop.curry atTop)
        (𝓝 (max 0 (-(zeroPair R m P P).re))) :=
  tendsto_const_nhds.max
    (Complex.continuous_re.continuousAt.tendsto.comp (hc.qpair hs hm hu h h).2.1).neg

end Thermal.Su2Construction
end

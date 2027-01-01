import SeaMeasured.Native

/-! A price is for a single ordinary row in the unnormalized probe density. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {κ : Type*} (o : ι → κ) (near : ι → ι → Prop)
variable {A B J M N : ℝ}
variable {τ K w C P : ℝ}
variable (i : Fin 4) (e : ι → Route r.geometry.n)
structure Price (t : ℝ) (f : Ω → Row r.geometry.n) (P : ℝ) : Prop where
  finite : Integrable (SeaChiral.cost r U t f) μ
  bound : (∫ w, SeaChiral.cost r U t f w ∂μ) ≤ P * SeaZero.volume r t

theorem widen (ht : 0 < t) (hu : t ≤ 1) (h : Price r μ U t f A) (p : A ≤ B) :
    Price r μ U t f B :=
  ⟨h.finite,h.bound.trans (mul_le_mul_of_nonneg_right p (normalizer r ht hu).le)⟩

include law in
theorem traversal (g : Geometry I (fun j => (e j).root) near M N)
    (d : Distant r μ U I near i e (probe r τ)
      (C * r.spacing ^ 8 * SeaZero.volume r (probe r τ)))
    (hz : ∀ j ∈ I, 0 ≤ z j) (q : (∑ j ∈ I, z j ^ 2) ≤ r.spacing)
    (hu : probeMass r τ ≤ 1) (hb : Budget r (probeMass r τ) (costAt K w τ))
    (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hc : 0 ≤ C) (hs : N * r.spacing ^ 4 ≤ P)
    (h : r.spacing ^ 2 * Real.exp τ ≤ 1) :
    Price r μ U (probe r τ) (cluster r I (pathsOn r U i e) z)
      (r.spacing * pathPrice r M 3 K P C) := by
  obtain ⟨ht,u⟩ := probe_between r τ
  have a := path_energy r μ U I _ z law _ near g
    (native r μ U I law near i e ht (u.le.trans hu) d)
    hz q hu hb hK hw hm hn (by norm_num) hc hs h
  exact ⟨a.1,a.2⟩

#print axioms XuGap.SeaMeasured.Price
#print axioms XuGap.SeaMeasured.widen
#print axioms XuGap.SeaMeasured.traversal

end XuGap.SeaMeasured

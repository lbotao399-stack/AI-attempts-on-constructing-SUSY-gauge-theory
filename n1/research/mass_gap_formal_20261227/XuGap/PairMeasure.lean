import XuGap.RadialAxes
import XuGap.GradientFilter

/-!
# A single limit of unfiltered products supplies all shell measurements

The physical cutoffs remain fixed while the two sites are regularized.
The boost estimates enter only for the rescaled unfiltered fields.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {O V : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {T : ShellTranslations S.interiorCut Ω}
    {u : WeylPair} {w v : Momentum} {c : ℂ} {R : ℝ}
    {Q : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {W : ℝ → H →L[ℂ] H} {χ : CompactTransfer}
    {J : Momentum ≃ₗᵢ[ℝ] Momentum}


structure PairMotion (O V : Type) [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : JointSpectrum H)
    (u : WeylPair) (c : ℂ) (Q : ℝ → H →L[ℂ] H)
    (M : ℝ → ℝ → H →L[ℂ] H) (W : ℝ → H →L[ℂ] H) where
  motion : ∀ E : ℝ, 0 < E → E ≤ 1 →
    MotionLimit O V c (bandTranslate (rayMomentum S E u)) (bandAct (Q E) false) (log E⁻¹)
  move : ∀ E he hu, (motion E he hu).M = M E
  far : ∀ E he hu, (motion E he hu).W = W E

variable (a : PairMotion O V S u c Q M W)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (hq : ∀ E, 0 < E → Commute (S.cut E) (Q E) ∧ ∀ x, Commute (S.move x) (Q E))

def PairMotion.measured (a : PairMotion O V S u c Q M W)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (hq : ∀ E, 0 < E → Commute (S.cut E) (Q E) ∧ ∀ x, Commute (S.move x) (Q E))
    (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :=
  (a.motion E he hu).measure (T.filterAt χ.test E s)
    (S.translation_axes J u he hT χ.test s)
    (S.charge_axes J he hT (hq _ he).1 (hq _ he).2 χ.test s)

theorem PairMotion.measured_M (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :
    (a.measured hT hq χ he hu s).M = fun t => T.filterAt χ.test E s (M E t) := by
  funext t
  change T.filterAt χ.test E s ((a.motion E he hu).M t) = _
  rw [a.move]

theorem PairMotion.measured_W (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :
    (a.measured hT hq χ he hu s).W = T.filterAt χ.test E s (W E) := by
  change T.filterAt χ.test E s (a.motion E he hu).W = _
  rw [a.far]

theorem PairMotion.inside (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1)
    (s : ℝ) (ht : t ∈ Ioc 0 (log E⁻¹)) :
    Tendsto (fun n => ((a.measured hT hq χ he hu s).A n).scaledM t) atTop
      (𝓝 (shellRead χ.test (s*(exp t*E)) (S.radialOrbit J M t (exp t*E)))) := by
  rw [S.measure_radial J hT χ.test he s ht.1]
  have h := (a.measured hT hq χ he hu s).scaled_exact ht
  rw [a.measured_M] at h
  exact h

theorem PairMotion.terminal (χ : CompactTransfer) (he : 0 < E) (hu : E ≤ 1)
    (s : ℝ) :
    Tendsto (fun n => ((a.measured hT hq χ he hu s).A n).scaledW (log E⁻¹)) atTop
      (𝓝 (shellRead χ.test s (S.endOrbit J W E))) := by
  rw [S.measure_end J hT χ.test he hu s]
  have h := (a.measured hT hq χ he hu s).scaled_far
  rw [a.measured_W] at h
  exact h

#print axioms XuGap.PairMotion.measured_M
#print axioms XuGap.PairMotion.measured_W
#print axioms XuGap.PairMotion.inside
#print axioms XuGap.PairMotion.terminal

end XuGap

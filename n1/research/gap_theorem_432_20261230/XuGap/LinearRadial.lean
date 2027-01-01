import XuGap.ChartResolution
import XuGap.KernelOrder
import XuGap.SegmentIntegral
import XuGap.WordMaps

/-!
# The radial gradient is linear before finite parts are taken
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace XuGap

section

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V} {p q : Bool} {T t : ℝ}

def MultipletChart.gradientAt (hx : x ≠ 0) (s : V) (t : ℝ) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  let P := C.pair physicalUnit (two_sites (Real.exp_pos t) hx)
  (Real.exp t : ℂ) • ((P.flip s - P s).comp (F.oneForm (spaceVector x)))

theorem MultipletChart.gradientAt_apply (hx : x ≠ 0) (s : V) (t c : ℝ) (z : WeylPair) :
    C.gradientAt hx s t z c = C.logN x s (F.oneForm (spaceVector x) z) c t := rfl

theorem MultipletChart.logN_sum (hx : x ≠ 0) (s : V) (t c : ℝ) (z : WeylPair) :
    C.logN x s (F.oneForm (spaceVector x) z) c t =
      z 0 • C.logN x s (F.oneForm (spaceVector x) (spinUnit 0)) c t +
      z 1 • C.logN x s (F.oneForm (spaceVector x) (spinUnit 1)) c t := by
  simp only [← C.gradientAt_apply hx]
  conv_lhs => rw [← spin_coordinates z]
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]

end

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {m n : ℕ}
    {U : WilsonWord (H →L[ℂ] H)} {M : ℝ → ℝ → H →L[ℂ] H}

theorem WilsonAlong.enlarge
    (h : ∀ c, 0 < c → ∀ t, 0 ≤ t → S.restore m (U.field t) c = M c (-t)) (e : m ≤ n) :
    ∀ c, 0 < c → ∀ t, 0 ≤ t →
      S.restore n ((U.post (S.lower (n-m))).field t) c = M c (-t) := by
  intro c hc t ht
  rw [U.post_apply,S.raise_to _ e hc,h c hc t ht]

end XuGap

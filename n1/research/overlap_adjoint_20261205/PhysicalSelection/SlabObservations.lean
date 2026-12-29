import PhysicalSelection.ObservedSlabs
import XuGap.ActualOriginalShortOddReadLimit
import XuGap.OriginalU10ShortValidRead851

/-! Read the two and four physical lists before selection. No selected
cyclicity, parity information or lower bound on an interacting slab is
an input to this calculation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4500000
set_option maxRecDepth 5800
variable {H W V Y I J G Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    [Group G] [TopologicalSpace G] [Encodable I] [Encodable J] {S : JointSpectrum H}
    (F : ContinuumFields S.resolution (Bool × W)) [MeasurableSpace Λ]
    (M : Bool × W → OriginalU06HeatFamily851 S)
    (U : ObservedSlabs W) (free : List OriginalU10ShortAtom851 → ℂ)

structure SlabObservations (V Y : Type) [AddCommGroup V] [Module ℂ V] where
  R : V →ₗ[ℂ] H
  dense : Dense (↑(LinearMap.range R) : Set H)
  unit : V
  vacuum : R unit = F.vacuum
  A : ℕ → Module.End ℂ V
  C : ℕ → Module.End ℂ V
  heat : ℝ → Module.End ℂ V
  integral : ∀ n u v, (∫ x, U.f n x *
    ⟪R u,originalU10SlabPointKernel851 (M (true,U.label n)) (U.t n x - U.r n) (U.r n)
      (U.scale n * U.ε - U.t n x - U.r n) (U.y n x) (R v)⟫_ℂ) = ⟪R u,R (A n v)⟫_ℂ
  adj : ∀ n u v, ⟪R (A n u),R v⟫_ℂ = ⟪R u,R (C n v)⟫_ℂ
  shift : ∀ t : ℝ, 0 ≤ t → ∀ v : V, S.read (actualPhysicalHeatSymbol t) (R v) = R (heat t v)
  normAtom : ℕ → OriginalU10ShortAtom851 → Y
  ω : List Y → ℂ
  two : ∀ n, ⟪R (A n unit),R (A n unit)⟫_ℂ = ω (originalU10ShortTwoWord851.map (normAtom n))
  four : ∀ n T : ℕ, ⟪R (heat ((T:ℝ)*U.scale n) (C n (A n unit))),
      R (heat ((T:ℝ)*U.scale n) (C n (A n unit)))⟫_ℂ =
      ω ((originalU10ShortFourWord851 U.ε (T:ℝ)).map (normAtom n))
  r : Fin 4 → ℕ → ℝ
  small : ∀ i, Tendsto (r i) atTop (𝓝 0)
  measuredTwo : ∀ᶠ n in atTop,
    ‖ω (originalU10ShortTwoWord851.map (normAtom n)) - free originalU10ShortTwoWord851‖ ≤
      r 0 n + r 1 n + r 2 n + r 3 n
  s : Fin 4 → ℕ → ℕ → ℝ
  smallT : ∀ i T, Tendsto (s i T) atTop (𝓝 0)
  measuredFour : ∀ T : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop,
    ‖ω ((originalU10ShortFourWord851 U.ε (T:ℝ)).map (normAtom n)) -
      free (originalU10ShortFourWord851 U.ε (T:ℝ))‖ ≤
    s 0 T n + (s 1 T n + s 2 T n + s 3 T n) +
      3 * ((s 1 T n + s 2 T n + s 3 T n) * (2 * B + (s 1 T n + s 2 T n + s 3 T n)))

variable {F M U free} {p : Set Λ → H →L[ℂ] H} (P : ActualCentralPVM (F := F) p)
    (D : PhysicalCatalogue F p I J G)
    (hM : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f)
    (h0 : S.cut 0 F.vacuum = F.vacuum)
    (X : SlabObservations F M U free V Y)
    (positive : 0 < (free originalU10ShortTwoWord851).re)
    (cluster : Tendsto (fun T : ℕ => (free (originalU10ShortFourWord851 U.ε (T:ℝ))).re)
        atTop (𝓝 (((free originalU10ShortTwoWord851).re)^2)))

include P D hM h0 X positive cluster in
def SlabObservations.limits : SlabLimits F p (U.op M) := by
  have hRead : ∀ n u v, ⟪X.R u,U.op M n (X.R v)⟫_ℂ = ⟪X.R u,X.R (X.A n v)⟫_ℂ :=
    fun n u v => (U.read M n _ _).trans (X.integral n u v)
  have hn := fun n => (U.positive n).le
  refine ⟨U.center P D M hM h0,U.grade D M hM,U.scale,hn,_,positive,_,?_,?_,cluster⟩
  · simp_rw [originalU10ShortValidTwoRead851 X.R X.dense (F.vacuum:H) X.unit X.vacuum
      (U.op M) X.A hRead X.normAtom X.ω X.two]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (actualOriginalShortOddTwo_tendsto _ _ _ _ (X.small 0) (X.small 1) (X.small 2) (X.small 3)
        _ _ X.measuredTwo)
  · intro T
    simp_rw [originalU10ShortValidFourRead851 S X.R X.dense (F.vacuum:H) X.unit X.vacuum
      (U.op M) X.A X.C hRead X.adj X.heat X.shift U.scale hn U.ε X.normAtom X.ω X.four]
    obtain ⟨B,hB⟩ := X.measuredFour T
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (actualOriginalShortOddFour_tendsto _ _ _ _ (X.smallT 0 T) (X.smallT 1 T) (X.smallT 2 T)
        (X.smallT 3 T) _ _ B hB)

#print axioms XuGap.NativeSchwartz.SlabObservations
#print axioms XuGap.NativeSchwartz.SlabObservations.limits
end XuGap.NativeSchwartz

import SelectedSector.MatrixLift
import SelectedSector.OddDense
import XuGap.ActualOriginalPoincareFiber
import XuGap.ActualShapePushforward
import XuGap.LorentzCoreMap

/-! The grading is the original central spin lift on the same
physical space. The origin test involves transported vectors but
never assumes covariance of a smeared field. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}
variable {M N K : OriginalU06HeatFamily851 S}
variable {L : Type} [Group L] [TopologicalSpace L]
    (P : ActualOriginalPoincareFiber (L:=L) S)

def spinGrade (z : L) (hz : z*z = 1) : Grading S.resolution.smooth where
  sign := P.W z
  involution x := by
    change P.W z (P.W z x) = x
    rw [←P.prod,hz,P.one]
  hermitian := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x,P.W z y⟫_ℂ = ⟪P.W z x,y⟫_ℂ
    rw [←(P.W z).inner_map_map x (P.W z y),←P.prod,hz,P.one]
  preserves := P.action.core z

omit [CompleteSpace H] in
theorem spin_translate (g : L) (x : Momentum) (v : S.resolution.smooth) :
    P.action.transform g (S.translate x v) =
      S.translate (P.P g x) (P.action.transform g v) :=
  Subtype.ext (P.covariance g x v).symm

def SpinTest (D : Variations S V) (P : ActualOriginalPoincareFiber (L:=L) S)
    (g : L) (M N : OriginalU06HeatFamily851 S) : Prop :=
  Match D (boundary M) ((boundary N).pull (Rapid.motion P.action g) (Rapid.motion P.action g))

variable {P} {g : L}

theorem SpinTest.point (h : SpinTest D P g M N) (x : Momentum) (u v : S.resolution.smooth) :
    originalU06Read851 M x u v =
      originalU06Read851 N (P.P g x) (P.action.transform g u) (P.action.transform g v) := by
  have he (a b) : originalU06Origin851 M a b =
      originalU06Origin851 N (P.action.transform g a) (P.action.transform g b) :=
    Match.eq h a b
  have hh := he (S.translate (-x) u) (S.translate (-x) v)
  rw [spin_translate,spin_translate,map_neg] at hh
  exact hh

theorem SpinTest.smear (h : SpinTest D P g M N) (f : SpaceTest) (v : S.resolution.smooth) :
    P.action.transform g (originalU06ActualSmear851 M f v) =
      originalU06ActualSmear851 N (actualShapePush (P.P g) f) (P.action.transform g v) := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨y,rfl⟩ : ∃ y, P.action.transform g y = u :=
    ⟨_, P.action.transform_inv g u⟩
  rw [P.action.transform_inner]
  have he (Y : OriginalU06HeatFamily851 S) (a : SpaceTest) (s t : S.resolution.smooth) :
      ⟪s,originalU06ActualSmear851 Y a t⟫_ℂ = ∫ x, a x * originalU06Read851 Y x s t :=
    originalU06ActualSmear_sample851 Y a s t
  rw [he,he]
  have hh := actualShapePush_integral (P.P g) f
    (fun x => originalU06Read851 N x (P.action.transform g y) (P.action.transform g v))
  simpa only [smul_eq_mul,←h.point] using hh.symm

#print axioms XuGap.SelectedSector.spinGrade
#print axioms XuGap.SelectedSector.spin_translate
#print axioms XuGap.SelectedSector.SpinTest
#print axioms XuGap.SelectedSector.SpinTest.point
#print axioms XuGap.SelectedSector.SpinTest.smear
end XuGap.SelectedSector

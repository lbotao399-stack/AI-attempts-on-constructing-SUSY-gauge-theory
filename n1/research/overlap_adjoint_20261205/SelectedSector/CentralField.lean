import SelectedSector.CentralSpin
import XuGap.ActualCommonRNContinuumFields

/-! The position of the spin centre is tested in the original
spacetime. Its action on a field is read at one point only. -/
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

theorem central_shape (z : L) (hp : ∀ x, P.P z x = x)
    (N : OriginalU06HeatFamily851 S) (f : SpaceTest) :
    originalU06ActualSmear851 N (actualShapePush (P.P z) f) = originalU06ActualSmear851 N f := by
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have he (g : SpaceTest) : ⟪u,originalU06ActualSmear851 N g v⟫_ℂ =
      ∫ x, g x * originalU06Read851 N x u v := originalU06ActualSmear_sample851 N g u v
  rw [he,he]
  simpa only [smul_eq_mul,hp] using actualShapePush_integral (P.P z) f
    (fun x => originalU06Read851 N x u v)

variable {P} {p : Bool} {z : L}

theorem central_label (h : Match D (boundary N)
    ((boundary M).scale (actualRNFieldParityScalar p))) (f : SpaceTest) :
    originalU06ActualSmear851 N f =
      if p then -originalU06ActualSmear851 M f else originalU06ActualSmear851 M f := by
  rw [h.smul_smear]
  cases p
  · exact one_smul ℂ (originalU06ActualSmear851 M f)
  · exact neg_one_smul ℂ (originalU06ActualSmear851 M f)

theorem SpinTest.sign (h : SpinTest D P z M N) (hz : z*z = 1) (hp : ∀ x, P.P z x = x)
    (he : Match D (boundary N) ((boundary M).scale (actualRNFieldParityScalar p)))
    (f : SpaceTest) :
    Signed (spinGrade P z hz).core (originalU06ActualSmear851 M f) p := by
  intro v
  have hh := h.smear f v
  rw [central_shape P z hp,central_label he] at hh
  cases p <;> exact hh

theorem Signed.homogeneous {Γ : Grading S.resolution.smooth}
    {A : CoreField S.resolution.smooth} (h : Signed Γ.core A.act p) :
    A.Homogeneous Γ p := by
  intro v
  have he := h v
  cases p
  · exact (congrArg Subtype.val he).symm
  · change Γ.core (A.act v) = -(A.act (Γ.core v)) at he
    have hx : A.act (Γ.core v) = -(Γ.core (A.act v)) := by rw [he,neg_neg]
    exact congrArg Subtype.val hx

#print axioms XuGap.SelectedSector.central_shape
#print axioms XuGap.SelectedSector.central_label
#print axioms XuGap.SelectedSector.SpinTest.sign
#print axioms XuGap.SelectedSector.Signed.homogeneous
end XuGap.SelectedSector

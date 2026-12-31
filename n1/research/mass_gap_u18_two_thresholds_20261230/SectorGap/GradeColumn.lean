import SectorGap.ChargeLaws
import XuGap.ActualCommonRNSelectedBare

/-!
# The same grading and compact test fields after registration

The sign operator is fixed. Its commutation with the physical energy
generator follows by differentiating the translation intertwiner.
-/

noncomputable section
open XuGap
open scoped InnerProductSpace
namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L ι)

def signField : CoreField S.resolution.smooth where
  act := Z.fields.grade.core
  back := Z.fields.grade.core
  formal x y := by
    change ⟪Z.fields.grade.sign x,(y:H)⟫_ℂ = ⟪(x:H),Z.fields.grade.sign y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,Z.fields.grade.hermitian]

theorem sign_stays : Stays S Z.fields.grade.core := by
  have hc : Commute (Z.fields.susy.P 0) Z.fields.grade.core := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact Z.generator_map 0 Z.fields.grade.sign v (Z.fields.grade.core v) rfl
      (fun t => Z.grading _)
  intro e he x hx
  exact Z.energy.preserve he _ hc (norm_nonneg Z.fields.grade.sign)
    (fun v _ => Z.fields.grade.sign.le_opNorm (v:H)) hx

theorem grade_band (k : ℕ) :
    Commute Z.fields.grade.sign (S.resolution.band k) := by
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal ?_
    (isClosed_eq (Z.fields.grade.sign * S.resolution.band k).continuous
      (S.resolution.band k * Z.fields.grade.sign).continuous) (S.resolution.dense x)
  intro y hy
  exact (band_act (signField Z) (sign_stays Z) (sign_stays Z) k ⟨y,hy⟩).symm

theorem graded_col (F : CoreField S.resolution.smooth) (c : ℂ)
    (e : ∀ v : S.resolution.smooth, (F.act (Z.fields.grade.core v) : H) =
      c • Z.fields.grade.sign (F.act v)) (k : ℕ) :
    col S F k * Z.fields.grade.sign = c • (Z.fields.grade.sign * col S F k) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : piece S k (Z.fields.grade.sign x) = Z.fields.grade.core (piece S k x) :=
    Subtype.ext (DFunLike.congr_fun (grade_band Z k).eq x).symm
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,col_value,col_value,hx,e]

theorem odd_col (F : CoreField S.resolution.smooth)
    (e : F.act * Z.fields.grade.core = -(Z.fields.grade.core * F.act)) (k : ℕ) :
    col S F k * Z.fields.grade.sign = (-1:ℂ) • (Z.fields.grade.sign * col S F k) := by
  refine graded_col Z F (-1) ?_ k
  intro v
  rw [neg_smul,one_smul]
  exact congrArg (fun a : Module.End ℂ S.resolution.smooth => (a v : H)) e

theorem odd_q (i : Fin 2) (k : ℕ) :
    (Q Z i).col k * Z.fields.grade.sign =
      (-1:ℂ) • (Z.fields.grade.sign * (Q Z i).col k) :=
  odd_col Z (chargeField Z i) (Z.fields.oddQ i) k

theorem odd_b (i : Fin 2) (k : ℕ) :
    (B Z i).col k * Z.fields.grade.sign =
      (-1:ℂ) • (Z.fields.grade.sign * (B Z i).col k) :=
  odd_col Z (chargeField Z i).reverse (Z.fields.oddBar i) k

theorem homogeneous (i : ι) (f : SpaceTest) (k : ℕ) :
    ((fields Z).forward i f).cols k * Z.fields.grade.sign =
      actualRNFieldParityScalar ((fields Z).parity i) •
        (Z.fields.grade.sign * ((fields Z).forward i f).cols k) := by
  refine graded_col Z (Z.fields.smear i f)
    (actualRNFieldParityScalar (Z.fields.parity i)) ?_ k
  intro v
  rw [Z.fields.odd_even i f v,Grading.output,actualRNFieldParityScalar]
  split <;> simp

variable {W : Type} (X : ContinuumSector S L (Bool × W))

def selected : ContinuumFields S.resolution (Bool × W) :=
  actualRNSelectedFields (fields X) (Q X) (B X) (laws X) X.fields.grade.sign
    X.fields.grade.involution X.fields.grade.hermitian (grade_band X)
    X.fields.vacuum X.fields.normalized X.fields.evenVacuum (odd_q X) (odd_b X) (homogeneous X)

theorem smear (i : Bool × W) (f : SpaceTest) :
    (selected X).smear i f = X.fields.smear i f :=
  full_core X (X.fields.smear i f)

theorem read (i : Bool × W) (x : Momentum) (u v : S.resolution.smooth) :
    ((selected X).form i).read x u v = (X.fields.form i).read x u v :=
  point_read S (X.fields.form i) x u v

#print axioms SectorGap.Register.grade_band
#print axioms SectorGap.Register.homogeneous
#print axioms SectorGap.Register.smear
#print axioms SectorGap.Register.read

end SectorGap.Register

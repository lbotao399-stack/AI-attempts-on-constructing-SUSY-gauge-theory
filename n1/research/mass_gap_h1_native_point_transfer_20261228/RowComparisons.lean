import D4Bridge.FiniteSensors
import XuGap.EuclideanRows

/-! The three real covariance requirements are a single family of scalar linear comparisons of polynomial rows. This definition uses all three types of turns. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

abbrev MomentRow (V : Type) [AddCommGroup V] [Module ℂ V] (d m : ℕ) :=
  AngleIndex d → SlotPairing m V

def rowAt (ω : UnitSphere₃) (x y : SlotSpace m) : MomentRow V d m →ₗ[ℂ] V where
  toFun r := (∑ a, indexedMonomial d a ω • r a) x y
  map_add' r s := by
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,LinearMap.add_apply]
  map_smul' c r := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    simp_rw [smul_comm _ c,← Finset.smul_sum,LinearMap.smul_apply]

def allowedTurn (P : PointParity R) (B₀ : TensorBasis V)
    (g : (Momentum ≃ₗᵢ[ℝ] Momentum) × Module.End ℂ V) : Prop :=
  g = (LinearIsometryEquiv.refl ℝ Momentum,P.sign) ∨
  (∃ u, ∃ r : RestAxes B u, ∃ h : Λ, ∃ p : ∀ v, Z.action.onMomenta h v 0 = v 0,
    ∃ t : ℝ, g = ((Z.action.axesOfTime h p).trans (r.turn t),r.fieldTurn R B₀ h t)) ∨
  (∃ t : ℝ, g = (leftPlaneTurn t,B₀.angle B₀.leftLevel t))

abbrev TurnProbe (P : PointParity R) (B₀ : TensorBasis V) (m : ℕ) (I : Type) :=
  {g // allowedTurn P B₀ g} × UnitSphere₃ × Fin m × Fin m × I

def rowComparison (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (p : TurnProbe P B₀ m I) : MomentRow V d m →ₗ[ℂ] ℂ :=
  let (g,ω,i,k,spectator) := p
  let S := g.1.1
  let D := g.1.2
  let H := A.compress D
  (P₀.eval spectator).comp (D.comp (rowAt ω (slotUnit i) (slotUnit k)) -
    rowAt (sphereTurn S ω) (H (slotUnit i)) (H (slotUnit k)))

def totalRow (T : PolynomialRows V d m) (t : ℝ) : MomentRow V d m :=
  ∑ j, T.c j t • T.coeff j

theorem total_at (T : PolynomialRows V d m) (t : ℝ) (ω : UnitSphere₃) (x y : SlotSpace m) :
    rowAt ω x y (totalRow T t) = T.series t ω x y := by
  simp only [totalRow,map_sum,map_smul]
  rfl

theorem row_difference (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (g : {g // allowedTurn P B₀ g}) (ω : UnitSphere₃) (i k : Fin m) (a : I)
    (T : PolynomialRows V d m) (t : ℝ) :
    rowComparison P A P₀ (g,ω,i,k,a) (totalRow T t) =
    P₀.eval a (g.1.2 (T.series t ω (slotUnit i) (slotUnit k))) -
      P₀.eval a (T.series t (sphereTurn g.1.1 ω)
        (A.compress g.1.2 (slotUnit i)) (A.compress g.1.2 (slotUnit k))) := by
  simp only [rowComparison,LinearMap.comp_apply,LinearMap.sub_apply,total_at,map_sub]

#print axioms XuGap.NativeSchwartz.MomentRow
#print axioms XuGap.NativeSchwartz.rowAt
#print axioms XuGap.NativeSchwartz.allowedTurn
#print axioms XuGap.NativeSchwartz.TurnProbe
#print axioms XuGap.NativeSchwartz.rowComparison
#print axioms XuGap.NativeSchwartz.totalRow
#print axioms XuGap.NativeSchwartz.total_at
#print axioms XuGap.NativeSchwartz.row_difference
end XuGap.NativeSchwartz

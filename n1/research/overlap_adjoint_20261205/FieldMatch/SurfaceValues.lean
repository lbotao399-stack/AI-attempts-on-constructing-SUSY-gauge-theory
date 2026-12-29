import SurfaceCurrent

/-!
# Stabilized variations as measurements on polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

open Continuum (Tests Fields hookTests)

variable {S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {Λ : Type*} {F : Fields m t Λ}

open Compose (localPoly)
variable {X Y T U P : Ops D}

attribute [local instance] polynomialAdd

variable (J : LocalCurrent F) (A B : localPoly F univ)

def currentValue : Ops D := (current_fixed J A.property).choose

theorem current_settles :
    ∀ᶠ n in atTop, surfaceAction (reflectGrade F.grade) (J.op n) A.val = currentValue J A :=
  (current_fixed J A.property).choose_spec

def currentPoly : localPoly F univ :=
  ⟨currentValue J A,by
    obtain ⟨n,hn⟩ := (current_settles J A).exists
    rw [← hn]
    exact current_local J n A.property⟩

theorem current_add : currentValue J (A+B) = currentValue J A + currentValue J B := by
  obtain ⟨n,h,k,l⟩ := ((current_settles J (A+B)).and
    ((current_settles J A).and (current_settles J B))).exists
  rw [← h,← k,← l]
  exact map_add _ A.val B.val

theorem current_scalar (z : ℂ) : currentValue J (z • A) = z • currentValue J A := by
  obtain ⟨n,h,k⟩ := ((current_settles J (z • A)).and (current_settles J A)).exists
  rw [← h,← k]
  exact map_smul _ z A.val

def currentRead : localPoly F univ →ₗ[ℂ] H where
  toFun X := ((currentValue J X).act s.Ω:H)
  map_add' X Y := by rw [current_add]; rfl
  map_smul' z X := by rw [current_scalar]; rfl

theorem current_weak :
    Tendsto (fun n => ⟪(J.op n).act (polynomialStates F A),polynomialStates F B⟫_ℂ)
      atTop (𝓝 ⟪currentRead J A,(polynomialStates F B:H)⟫_ℂ) := by
  have v := J.vacuum _ ((localPoly F univ).mul_mem
    (polynomial_dagger (polynomial_reflect A.property)) B.property)
  have h := (tendsto_const_nhds
    (x := ⟪(currentValue J A).act s.Ω,B.val.act s.Ω⟫_ℂ)).add v
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [current_settles J A] with n hn
  change ⟪(currentValue J A).act s.Ω,B.val.act s.Ω⟫_ℂ +
    ⟪(J.op n).act s.Ω,(reflectGrade F.grade A.val).dagger.act (B.val.act s.Ω)⟫_ℂ =
    ⟪(J.op n).act (A.val.act s.Ω),B.val.act s.Ω⟫_ℂ
  rw [← hn,surface_apply,← (reflectGrade F.grade A.val).pair]
  change ⟪(J.op n).act (A.val.act s.Ω) - (reflectGrade F.grade A.val).act ((J.op n).act s.Ω),
    B.val.act s.Ω⟫_ℂ + _ = _
  rw [inner_sub_left,sub_add_cancel]

#print axioms XuGap.EnergyUnits.current_settles
#print axioms XuGap.EnergyUnits.current_add
#print axioms XuGap.EnergyUnits.current_scalar
#print axioms XuGap.EnergyUnits.current_weak

end EnergyUnits
end XuGap

import LocalBounds.RightCasimir
import LocalBounds.MiddleSlot
/-! The computed Casimir on the defining dotted representation and
all symmetric powers. Only the pure-power transformation law is used. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable (poly : tensorOrbits A)

theorem Compose.upper_north (u : ℂ) : dottedImage (curveE u) (1,0) = (1,0) := by
  rw [(dotted_columns _).1]
  simp [matrixColumn,curveE,bar]

theorem Compose.lower_north (u : ℂ) : dottedImage (curveF u) (1,0) = (1,conj u) := by
  rw [(dotted_columns _).1]
  simp [matrixColumn,curveF,bar]

theorem Compose.cartan_north (u : ℂ) :
    dottedImage (curveH u) (1,0) = conj (Complex.exp u) • ((1,0) : Z) := by
  rw [(dotted_columns _).1]
  simp [matrixColumn,curveH,complexAxis,bar,mul_div_cancel_left₀]

theorem Compose.fundamental_casimir {f : Z →ₗ[ℂ] V}
    (h : ∀ r y, A r (f y) = f (dottedImage r y)) :
    rightCasimir poly (f (1,0)) = (3/4:ℂ) • f (1,0) := by
  have a (u : ℂ) : A (curveH u) (f (1,0)) = conj (Complex.exp ((↑(1:ℕ):ℂ)*u)) • f (1,0) := by
    rw [h,cartan_north,map_smul,Nat.cast_one,one_mul]
  have b (u : ℂ) : A (curveE u) (f (1,0)) = f (1,0) := by rw [h,upper_north]
  rw [casimir_top poly 1 b a]
  norm_num

theorem Compose.dotted_top {n : ℕ} {L : slotArray n →ₗ[ℂ] V} (h : slotTensor A L) :
    rightCasimir poly (L (slotPower n (1,0))) =
      ((n:ℂ)*(n+2)/4) • L (slotPower n (1,0)) := by
  apply casimir_top poly n
  · intro u
    rw [h,upper_north]
  intro u
  rw [h,cartan_north,slot_scale,map_smul,Complex.exp_nat_mul,map_pow]

theorem Compose.dotted_casimir {n : ℕ} {L : slotArray n →ₗ[ℂ] V} (h : slotTensor A L)
    (y : slotArray n) :
    rightCasimir poly (L y) = ((n:ℂ)*(n+2)/4) • L y := by
  let N := LinearMap.ker (rightCasimir poly - ((n:ℂ)*(n+2)/4) • (LinearMap.id : Module.End ℂ V))
  have eq (x : V) : x ∈ N ↔ rightCasimir poly x = ((n:ℂ)*(n+2)/4) • x := by
    simp only [N,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,sub_eq_zero]
  apply (eq _).mp
  refine slot_power_span n Set.univ isOpen_univ Set.univ_nonempty L N ?_ y
  intro u _
  apply (eq _).mpr
  rw [← lower_north,← h,casimir_commute,dotted_top poly h,map_smul]

theorem Compose.middle_casimir {k : ℕ} {J : slotArray (2*k+3) →ₗ[ℂ] V} (h : slotTensor A J) :
    rightCasimir poly (J (middleDotted k)) =
      (((k:ℂ)+3/2)*((k:ℂ)+5/2)) • J (middleDotted k) := by
  rw [dotted_casimir poly h]
  push_cast
  module

#print axioms XuGap.Compose.upper_north
#print axioms XuGap.Compose.lower_north
#print axioms XuGap.Compose.cartan_north
#print axioms XuGap.Compose.fundamental_casimir
#print axioms XuGap.Compose.dotted_top
#print axioms XuGap.Compose.dotted_casimir
#print axioms XuGap.Compose.middle_casimir
end XuGap

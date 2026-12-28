import Longitudinal

/-!
# Transfer derivative in each of the four original coordinates

Keep the complex coefficients outside the real differentiations.
The resulting identity applies to the transverse Pauli entry and
the physical displacement, with no change of Fourier convention.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


open SpatialInsertion
variable {t b : ℝ} {y : Z} {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}

theorem coordinate_transfer (g : Generators m) (he : 0 < e)
    (f : CompactTransfer) (A : OpH) (i : Fin 4) :
    let X := operatorTest m e f A
    s.right he.le (g.π i) * X - X * s.right he.le (g.π i) =
      transferLine m e A (fun k => f.f k * (k i : ℂ)) := by
  let U := operatorOrbit m
  let G := s.right he.le (g.π i)
  let L : (OpH) →L[ℂ] (OpH) := Complex.I •
    (ContinuousLinearMap.mul ℂ (OpH) G - (ContinuousLinearMap.mul ℂ (OpH)).flip G)
  let b := weightedTest f (Complex.I • slot i)
  let w := UniformGradient.axis i
  have h (k) : b.f k = f.f k * (Complex.I * (⟪w,k⟫_ℝ : ℂ)) := by
    rw [show ⟪w,k⟫_ℝ = k i by rw [show w = EuclideanSpace.single i 1 from rfl,
      EuclideanSpace.inner_single_left,map_one,one_mul]]
    rfl
  have ha := U.raw_cont e A
  obtain ⟨b₀,ba⟩ := U.raw_bound e A
  have hb : Continuous (L ∘ U.raw e A) := L.continuous.comp ha
  have bb (x) : ‖(L ∘ U.raw e A) x‖ ≤ ‖L‖ * b₀ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ba x) (norm_nonneg _))
  have hd (x) : HasLineDerivAt ℝ (U.raw e A) ((L ∘ U.raw e A) x) x w := by
    have hw : coordinates w = Hook.e i := by
      funext j
      simp [w,UniformGradient.axis,coordinates,Hook.e,EuclideanSpace.single_apply,Pi.single_apply]
    simp only [HasLineDerivAt,Orbit.raw,Function.comp_apply,map_add,map_smul,hw]
    exact orbit_bracket g he A i (coordinates x)
  have hL : L (operatorTest m e f A) = operatorTest m e b A := by
    change L (offsetRead (U.raw e A) 0 f) = offsetRead (U.raw e A) 0 b
    refine Eq.trans ?_ (offset_derivative f _ _ h ha hb ba bb hd)
    unfold offsetRead
    rw [← L.integral_comp_comm (offsetRead_integrable f _ 0 ha ba)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    rfl
  intro X
  apply smul_right_injective (OpH) Complex.I_ne_zero
  change L (operatorTest m e f A) = Complex.I • transferLine m e A _
  rw [hL,← transfer_line,← map_smul]
  apply congrArg (transferLine m e A)
  funext k
  change f.f k * (Complex.I * (k i : ℂ)) = Complex.I * (f.f k * (k i : ℂ))
  ring

def cutLinear (g : Generators m) (he : 0 ≤ e) (c : Fin 4 → ℂ) : OpH :=
  ∑ i, c i • s.right he (g.π i)

theorem linear_transfer (g : Generators m) (he : 0 < e)
    (f : CompactTransfer) (A : OpH) (c : Fin 4 → ℂ) :
    let X := operatorTest m e f A
    cutLinear g he.le c * X - X * cutLinear g he.le c =
      transferLine m e A (fun k => f.f k * ∑ i, c i * (k i : ℂ)) := by
  intro X
  rw [cutLinear,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  have eq : (fun k => f.f k * ∑ i, c i * (k i : ℂ)) =
      ∑ i, c i • (fun k : Momentum => f.f k * (k i : ℂ)) := by
    funext k
    rw [Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change f.f k * (c i * _) = c i * (f.f k * _)
    ring
  rw [eq,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul]
  exact congrArg (fun Y => c i • Y) (coordinate_transfer g he f A i)

#print axioms XuGap.EnergyUnits.coordinate_transfer
#print axioms XuGap.EnergyUnits.linear_transfer
end EnergyUnits
end XuGap

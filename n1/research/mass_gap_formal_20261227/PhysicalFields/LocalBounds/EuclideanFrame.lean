import LocalBounds.EuclideanJet
/-! Coordinates of the Euclidean shell in Appendix A and B.1.
The false column is z. The true column is (-conj z₂, conj z₁).
The Wirtinger operators are actual complex combinations of real
directional derivatives, not formal derivatives in four real slots. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

abbrev Compose.euIndex := Bool × Fin 2

def Compose.euLinear (i : euIndex) : Z →L[ℝ] ℂ :=
  let a : Z →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
  let b : Z →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ
  if i.1 then
    if i.2 = 0 then -(Complex.conjCLE.toContinuousLinearMap.comp b)
    else Complex.conjCLE.toContinuousLinearMap.comp a
  else if i.2 = 0 then a else b

def Compose.euCoordinate (i : euIndex) : euTest :=
  ⟨euLinear i,show ContDiff ℝ ∞ (euLinear i) from (euLinear i).contDiff⟩

def Compose.euBasis (i : euIndex) (a : ℂ) : Z :=
  if i.1 then
    if i.2 = 0 then (0,-conj a) else (conj a,0)
  else if i.2 = 0 then (a,0) else (0,a)

def Compose.euPartial (i : euIndex) : Module.End ℂ euTest :=
  (1/2:ℂ) • (euD (euBasis i 1) - Complex.I • euD (euBasis i Complex.I))

theorem Compose.eu_coordinates (z : Z) :
    ((euCoordinate (false,0)).val z,(euCoordinate (false,1)).val z) = z ∧
    ((euCoordinate (true,0)).val z,(euCoordinate (true,1)).val z) = (-conj z.2,conj z.1) := by
  simp [euCoordinate,euLinear]

theorem Compose.eu_partial_value (i : euIndex) (f : euTest) (x : Z) :
    (euPartial i f).val x = (1/2:ℂ) *
      (fderiv ℝ f.val x (euBasis i 1) - Complex.I * fderiv ℝ f.val x (euBasis i Complex.I)) :=
  rfl

theorem Compose.eu_coordinate_dual (i j : euIndex) :
    (1/2:ℂ) * (euLinear j (euBasis i 1) -
      Complex.I * euLinear j (euBasis i Complex.I)) = if i = j then 1 else 0 := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [euBasis,euLinear,Complex.I_mul_I]

theorem Compose.eu_partial_coord (i j : euIndex) :
    euPartial i (euCoordinate j) = if i = j then 1 else 0 := by
  apply Subtype.ext
  funext x
  rw [eu_partial_value]
  change (1/2:ℂ) * (fderiv ℝ (euLinear j) x (euBasis i 1) -
    Complex.I * fderiv ℝ (euLinear j) x (euBasis i Complex.I)) = _
  rw [(euLinear j).hasFDerivAt.fderiv,eu_coordinate_dual]
  split <;> rfl

theorem Compose.eu_partial_commute (i j : euIndex) (f : euTest) :
    euPartial i (euPartial j f) = euPartial j (euPartial i f) := by
  simp only [euPartial,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub]
  simp only [eu_commute (euBasis j 1),eu_commute (euBasis j Complex.I)]
  module

theorem Compose.eu_partial_multiply (i j : euIndex) (f : euTest) :
    euPartial i (euCoordinate j * f) =
      euCoordinate j * euPartial i f + if i = j then f else 0 := by
  have e : euPartial i (euCoordinate j * f) =
      euPartial i (euCoordinate j) * f + euCoordinate j * euPartial i f := by
    simp only [euPartial,LinearMap.smul_apply,LinearMap.sub_apply,eu_leibniz,smul_mul_assoc,
      mul_smul_comm,sub_mul,mul_sub]
    module
  rw [e,eu_partial_coord]
  split <;> simp [add_comm]

theorem Compose.eu_partial_annulus (i : euIndex) {f : euTest} (h : f ∈ euAnnulus) :
    euPartial i f ∈ euAnnulus :=
  euAnnulus.smul_mem _ (euAnnulus.sub_mem (eu_annulus_deriv _ h)
    (euAnnulus.smul_mem _ (eu_annulus_deriv _ h)))

#print axioms XuGap.Compose.eu_coordinates
#print axioms XuGap.Compose.eu_partial_value
#print axioms XuGap.Compose.eu_coordinate_dual
#print axioms XuGap.Compose.eu_partial_coord
#print axioms XuGap.Compose.eu_partial_commute
#print axioms XuGap.Compose.eu_partial_multiply
#print axioms XuGap.Compose.eu_partial_annulus
end XuGap

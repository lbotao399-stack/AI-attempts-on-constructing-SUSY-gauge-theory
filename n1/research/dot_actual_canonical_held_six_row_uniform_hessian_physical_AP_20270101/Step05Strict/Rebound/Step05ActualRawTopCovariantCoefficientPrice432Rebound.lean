import Step05ActualRawTopPhysicalCovariantFaceSeries432Rebound

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

/-- Ordinary real coefficient factorial identity, used once
in the two genuine Cauchy coefficient convolutions. -/
theorem rawTopRealFactorialChoose432(k j:ℕ)(h:j≤k):
    ((j.factorial:ℝ)⁻¹)*(((k-j).factorial:ℝ)⁻¹)=
      ((k.factorial:ℝ)⁻¹)*(k.choose j:ℝ):=by
  have h1:((j.factorial:ℝ))≠0:=by exact_mod_cast Nat.factorial_ne_zero j
  have h2:(((k-j).factorial:ℝ))≠0:=by exact_mod_cast Nat.factorial_ne_zero (k-j)
  have h3:((k.factorial:ℝ))≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h4:(k.choose j:ℝ)*(j.factorial:ℝ)*((k-j).factorial:ℝ)=k.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp
  linear_combination -h4

theorem rawTopRealExpCoeffConvolution432(x y:ℝ)(k:ℕ):
    (∑j∈Finset.range (k+1), (x^j/(j.factorial:ℝ))*(y^(k-j)/((k-j).factorial:ℝ)))=
      (x+y)^k/(k.factorial:ℝ):=by
  rw [add_pow,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h:j≤k:=by have :=Finset.mem_range.mp hj;omega
  simp only [div_eq_mul_inv]
  calc
    _=x^j*y^(k-j)*(((j.factorial:ℝ)⁻¹)*(((k-j).factorial:ℝ)⁻¹)):=by ring
    _=_:=by rw [rawTopRealFactorialChoose432 k j h];ring

theorem rawTopPhysicalFaceLieCoeffPrice432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hA:∀e,‖rawTopPhysicalStoredMatrix432 A e‖≤B):
    ‖rawTopPhysicalFaceLieCoeff432 A x i j k‖≤
      ‖rawTopLieProjectionCLM432‖*((4*B)^k/(k.factorial:ℝ)):=by
  rw [←rawTopPhysicalLieCoeffCLM432]
  refine (rawTopLieProjectionCLM432.le_opNorm _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [rawTopPhysicalFaceRoute432,div_eq_mul_inv,mul_comm] using
    rawTopPhysicalPathCoeffPrice432 A x (rawTopPhysicalFaceRoute432 i j) k B hB hA

/-- Exact shape of the nonnegative covariant triple bound.
Two ordered Cauchy sums, same coefficient scales and factorial,
no artificial number of path placements. -/
theorem rawTopCovariantTriplePriceSum432(x y z:ℝ)(k:ℕ):
    (∑a∈Finset.range (k+1),∑b∈Finset.range (k-a+1),
      (x^a/(a.factorial:ℝ))*(y^b/(b.factorial:ℝ))*(z^(k-a-b)/((k-a-b).factorial:ℝ)))=
      (x+y+z)^k/(k.factorial:ℝ):=by
  simp_rw [mul_assoc,←Finset.mul_sum,rawTopRealExpCoeffConvolution432]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalFaceLieCoeffPrice432
#print axioms Step17Source.Occupied.Marked.rawTopCovariantTriplePriceSum432

import Step05ActualRawTopCovariantCoefficientPrice432Rebound

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

/-- Exact physical covariant leaf coefficient majorant:
two actual path factors and one actual four-link curvature
factor, with two Cauchy sums and the same physical color
projection. No extra factorial or independent path fit. -/
theorem rawTopPhysicalCovariantLeafPrice432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(k:ℕ)(a:Fin 3)(B:ℝ)(hB:0≤B)
    (hA:∀e,‖rawTopPhysicalStoredMatrix432 A e‖≤B):
    |rawTopPhysicalCovFaceCoeff432 A x p i j k a|≤
      ‖rawTopColorCoeffCLM432 a‖*‖rawTopLieProjectionCLM432‖*
        (((2*(p.length:ℝ)+4)*B)^k/(k.factorial:ℝ)):=by
  let W:=fun b=>rawTopPhysicalPathCoeff432 A x p b
  let F:=fun b=>rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j b
  let L:ℝ:=(p.length:ℝ)*B
  let M:Mat2:=∑u∈Finset.range (k+1),∑v∈Finset.range (k-u+1),W u*F v*star (W (k-u-v))
  have hw:∀b,‖W b‖≤L^b/(b.factorial:ℝ):=by
    intro b
    simpa [W,L,div_eq_mul_inv,mul_comm] using rawTopPhysicalPathCoeffPrice432 A x p b B hB hA
  have hf:∀b,‖F b‖≤‖rawTopLieProjectionCLM432‖*((4*B)^b/(b.factorial:ℝ)):=
    fun b=>rawTopPhysicalFaceLieCoeffPrice432 A (endSigned x p) i j b B hB hA
  have hterm : ∀u v:ℕ, ‖W u*F v*star (W (k-u-v))‖≤
      ‖rawTopLieProjectionCLM432‖*((L^u/(u.factorial:ℝ))*((4*B)^v/(v.factorial:ℝ))*
        (L^(k-u-v)/((k-u-v).factorial:ℝ))) :=by
    intro u v
    calc
      _≤(‖W u‖*‖F v‖)*‖W (k-u-v)‖:=by
        rw [←norm_star (W (k-u-v))]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _≤(L^u/(u.factorial:ℝ)*(‖rawTopLieProjectionCLM432‖*((4*B)^v/(v.factorial:ℝ))))*
          (L^(k-u-v)/((k-u-v).factorial:ℝ)):=by
        gcongr
        · exact hw u
        · exact hf v
        · exact hw (k-u-v)
      _=_:=by ring
  have hM:‖M‖≤‖rawTopLieProjectionCLM432‖*
      ((L+4*B+L)^k/(k.factorial:ℝ)):=by
    unfold M
    calc
      _≤∑u∈Finset.range (k+1),∑v∈Finset.range (k-u+1),‖W u*F v*star (W (k-u-v))‖:=by
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _=>norm_sum_le _ _)
      _≤∑u∈Finset.range (k+1),∑v∈Finset.range (k-u+1),
          ‖rawTopLieProjectionCLM432‖*((L^u/(u.factorial:ℝ))*((4*B)^v/(v.factorial:ℝ))*
              (L^(k-u-v)/((k-u-v).factorial:ℝ))):=by
        exact Finset.sum_le_sum fun u _=>Finset.sum_le_sum fun v _=>hterm u v
      _=_:=by
        simp_rw [←Finset.mul_sum,rawTopCovariantTriplePriceSum432]
  change |rawTopColorCoeffCLM432 a M|≤_
  rw [←Real.norm_eq_abs]
  calc
    _≤‖rawTopColorCoeffCLM432 a‖*‖M‖:=(rawTopColorCoeffCLM432 a).le_opNorm M
    _≤‖rawTopColorCoeffCLM432 a‖*(‖rawTopLieProjectionCLM432‖*((L+4*B+L)^k/(k.factorial:ℝ))):=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _=_:=by
      have hL:L+4*B+L=(2*(p.length:ℝ)+4)*B:=by dsimp [L];ring
      rw [hL]
      ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalCovariantLeafPrice432

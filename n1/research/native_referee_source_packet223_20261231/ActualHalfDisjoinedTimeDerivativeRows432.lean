import ActualHalfDisjoinedCenteredSlabShift432
import ActualHalfDisjoinedTransportedSpectrum432
import ActualPrePointPrimitiveRow432
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Actual target-frame temporal derivative row after the
known positive heat split. Every spectral factor is the transported
old physical cone moment, not an abstract estimate on an unbounded
generator. This is the finite operator sum of Operators(21),(22). -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper GoT GoT.Theory Complex Filter
open scoped BigOperators
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualTimeHeatMoment (P : PoincareRep H) (κ : ℝ→GoT.Test)
    (e : ℝ) (j : ℕ) : BoundedRow H :=
  Spectral.actualResidualOperator P κ (List.replicate j (0:Fin 4)) (e,0)

/-- In target frame the sign is (-1)^i on the LEFT moment
because the target time increases towards the later side. -/
def actualTargetTimeDerivativeRow (P : PoincareRep H) (κ : ℝ→GoT.Test)
    (e : ℝ) (J : ℕ) (B : BoundedRow H) : BoundedRow H :=
  ∑ i : Fin (J+1), ((-1:ℂ)^i.val * (J.choose i.val:ℂ)) •
    (actualTimeHeatMoment P κ e i.val * B *
      actualTimeHeatMoment P κ e (J-i.val))

theorem actualTimeHeatMomentNorm (P : PoincareRep H) (sp : P.SpectrumIn forwardCone)
    {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ) (e : ℝ) (he : 0<e) (j : ℕ) :
    ‖actualTimeHeatMoment P κ e j‖≤j.factorial/e^j := by
  simpa [actualTimeHeatMoment,Spectral.actualResidualOperator,
    Spectral.actualResidualMomentTest] using
    Spectral.actualResidualMomentNorm P sp hκ e he (0:E4)
      (List.replicate j (0:Fin 4))

/-- Actual derivative of each heat moment, extracted from the
same transported joint spectrum. The next moment is the exact row. -/
theorem actualTimeHeatMomentDerivative (P : PoincareRep H)
    (sp : P.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (e : ℝ) (he : 0<e) (j : ℕ) :
    HasDerivAt (fun t=>actualTimeHeatMoment P κ t j)
      (-actualTimeHeatMoment P κ e (j+1)) e := by
  have hc : HasDerivAt (fun t : ℝ=>(t,(0:E4))) (1,0) e :=
    (hasDerivAt_id e).prodMk (hasDerivAt_const e (0:E4))
  have hd := (Spectral.actualResidualHasFDerivAt P sp hκ
    (List.replicate j (0:Fin 4)) (e,0) he).comp_hasDerivAt e hc
  simpa [actualTimeHeatMoment,Spectral.actualResidualDifferential,
    Spectral.actualDirectionCLM,Function.comp_def,List.replicate_succ] using hd


/-- Actual first derivative of every pair of heat moments
around the true bounded slab. Iteration gives the literal binomial
in the time derivative row; differentiation of the profile itself
has the opposite sign in the target coordinate. -/
theorem actualTargetTimeHeatPairDerivative (P : PoincareRep H)
    (sp : P.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (e σ : ℝ) (hm : 0<e-σ) (hp : 0<e+σ) (i j : ℕ)
    (B : BoundedRow H) :
    HasDerivAt (fun t=>actualTimeHeatMoment P κ (e-t) i * B *
      actualTimeHeatMoment P κ (e+t) j)
      (actualTimeHeatMoment P κ (e-σ) (i+1) * B *
        actualTimeHeatMoment P κ (e+σ) j -
        actualTimeHeatMoment P κ (e-σ) i * B *
        actualTimeHeatMoment P κ (e+σ) (j+1)) σ := by
  have hL : HasDerivAt (fun t : ℝ=>actualTimeHeatMoment P κ (e-t) i)
      (actualTimeHeatMoment P κ (e-σ) (i+1)) σ := by
    have h := (actualTimeHeatMomentDerivative P sp hκ (e-σ) hm i).scomp σ
      ((hasDerivAt_id σ).const_sub e)
    simpa [Function.comp_def] using h
  have hR : HasDerivAt (fun t : ℝ=>actualTimeHeatMoment P κ (e+t) j)
      (-actualTimeHeatMoment P κ (e+σ) (j+1)) σ := by
    have h := (actualTimeHeatMomentDerivative P sp hκ (e+σ) hp j).scomp σ
      ((hasDerivAt_id σ).const_add e)
    simpa [Function.comp_def] using h
  have h := (hL.mul (hasDerivAt_const σ B)).mul hR
  simpa [sub_eq_add_neg] using h


/-- All J moments cost e^{-J}, not e^{-2J}, for the exact
temporal primitive. The finite constant depends only on J. -/
theorem actualTargetTimeDerivativeRowNorm
    (P : PoincareRep H) (sp : P.SpectrumIn forwardCone)
    {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ) (e : ℝ) (he : 0<e)
    (J : ℕ) (B : BoundedRow H) :
    ‖actualTargetTimeDerivativeRow P κ e J B‖≤
      (∑ i : Fin (J+1), (J.choose i.val:ℝ)*i.val.factorial*(J-i.val).factorial) *
        (1/e^J)*‖B‖ := by
  have hb (i : Fin (J+1)) : i.val≤J := by omega
  have hsum (i : Fin (J+1)) :
      ‖((-1:ℂ)^i.val * (J.choose i.val:ℂ)) •
        (actualTimeHeatMoment P κ e i.val * B *
        actualTimeHeatMoment P κ e (J-i.val))‖≤
        ((J.choose i.val:ℝ)*i.val.factorial*(J-i.val).factorial)*(1/e^J)*‖B‖ := by
    rw [norm_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
    calc
      _ ≤ (J.choose i.val:ℝ) *
        (‖actualTimeHeatMoment P κ e i.val‖*‖B‖*
          ‖actualTimeHeatMoment P κ e (J-i.val)‖) := by
        gcongr
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (J.choose i.val:ℝ) *
        ((i.val.factorial/e^i.val)*‖B‖*((J-i.val).factorial/e^(J-i.val))) := by
        gcongr
        · exact actualTimeHeatMomentNorm P sp hκ e he _
        · exact actualTimeHeatMomentNorm P sp hκ e he _
      _ = _ := by
        have hi : i.val+(J-i.val)=J:=Nat.add_sub_of_le (hb i)
        have hp : e^i.val*e^(J-i.val)=e^J := by rw [←pow_add,hi]
        calc
          _ = ((J.choose i.val:ℝ)*i.val.factorial*(J-i.val).factorial) *
            (1/(e^i.val*e^(J-i.val)))*‖B‖ := by
              field_simp [ne_of_gt he]
              <;> ring
          _ = _ := by rw [hp]
  unfold actualTargetTimeDerivativeRow
  calc
    _ ≤ ∑ i : Fin (J+1), ‖((-1:ℂ)^i.val * (J.choose i.val:ℂ)) •
      (actualTimeHeatMoment P κ e i.val * B *
        actualTimeHeatMoment P κ e (J-i.val))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (J+1), ((J.choose i.val:ℝ)*i.val.factorial*(J-i.val).factorial)*
       (1/e^J)*‖B‖ := Finset.sum_le_sum fun i _=>hsum i
    _ = _ := by simp only [Finset.sum_mul]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTimeHeatMomentNorm
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTargetTimeDerivativeRowNorm

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTimeHeatMomentDerivative

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTargetTimeHeatPairDerivative

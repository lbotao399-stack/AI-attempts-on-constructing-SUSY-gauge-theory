import ActualHistoryUniformContourDet432
import ActualEllContourIntegralDerivative432

/-! Uniform actual circular integrand bound.  The true contour
radius/phase and the true modified metric are retained. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Interval Matrix.Norms.Elementwise

def actualHistUniformContourInvCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (max (actualHistUniformContourEntryCap432 J κmin row) 1)^(Fintype.card HistTwo)/
      (actualHistUniformContourDetLower432 row/2)

def actualHistUniformEllCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (actualHistUniformContourPointCap432 row+1)*
    actualHistUniformContourInvCap432 J κmin row*(row.fineRoot.upper/2)

theorem actualContourSqrtExpNormSquare432 (z:ℂ)(hz:z≠0):
    ‖Complex.exp (Complex.log z/2)‖^2=‖z‖:=by
  rw [Complex.norm_exp]
  have he:((Complex.log z)/2).re=Real.log ‖z‖/2:=by
    simp [Complex.div_re,Complex.normSq,Complex.log_re] <;> ring
  rw [he,pow_two,←Real.exp_add]
  convert Real.exp_log (norm_pos_iff.mpr hz) using 1 <;> ring

theorem actualDiagonalHistoryUniformEllIntegrandBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformContourWidth432 J κmin row))
    (t:ℝ)(a b:HistTwo):
    ‖actualEllComplexIntegrand432 steps row a b (p,(t:ℂ))‖≤
      actualHistUniformEllCap432 J κmin row:=by
  obtain ⟨hw,hw',hD⟩:=actualDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow t
  have wMod:= (actualDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg).1
  have hpM:p∈actualHistoryComplexBox432 (actualHistUniformModifiedWidth432 J κmin row.σfine):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hCap:0≤actualHistUniformContourEntryCap432 J κmin row:=by
    unfold actualHistUniformContourEntryCap432 actualHistUniformContourPointCap432 actualHistUniformModifiedEntryUpper432
    have hm:=hRow.rootPos
    have hM:=hm.trans_le hRow.rootOrdered
    have hc:=hRow.cdPos
    have hLo:=actualHistUniformModifiedInvLowerPositive432 J κmin hmin
    unfold actualHistUniformModifiedInvDetLower432
    positivity
  have hd:0<actualHistUniformContourDetLower432 row/2:=by
    unfold actualHistUniformContourDetLower432
    have hm:=hRow.rootPos
    positivity
  have hI:=actualHistoryMatrixInverseEntryBound432 (actualEllContourMatrix432 steps row p t) _ _ hCap hd (hD p hp)
    (actualDiagonalHistoryUniformContourEntryUpper432 J steps hA hJ κmin hmin hκ row hRow p hpM t) a b
  have hIcap:0≤actualHistUniformContourInvCap432 J κmin row:=(norm_nonneg _).trans hI
  have hz:actualEllContourPoint432 row t≠0:=by
    intro h
    have hZ:=actualEllContourPointRePositive432 row hRow.rootPos hRow.rootOrdered t
    rw [h] at hZ
    simp at hZ
  have hZ:=actualHistUniformContourPointUpper432 row hRow.rootPos hRow.rootOrdered t
  have hS:=actualContourSqrtExpNormSquare432 _ hz
  have hCz:0≤actualHistUniformContourPointCap432 row:=(norm_nonneg _).trans hZ
  have hS' : ‖Complex.exp (Complex.log (actualEllContourPoint432 row t)/2)‖≤
      actualHistUniformContourPointCap432 row+1:=by
    nlinarith [sq_nonneg (‖Complex.exp (Complex.log (actualEllContourPoint432 row t)/2)‖-1)]
  have hU:0≤row.fineRoot.upper:=hRow.rootPos.le.trans hRow.rootOrdered
  have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  change ‖Complex.exp (Complex.log (actualEllContourPoint432 row t)/2)*
    ((actualEllContourMatrix432 steps row p t)⁻¹ a b)*
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖≤_
  have hpNorm : ‖Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖=1 := by rw [Complex.norm_exp,he,Real.exp_zero]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hpNorm,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hS' hI (norm_nonneg _) (by linarith)) (by positivity)

theorem actualDiagonalHistoryUniformEllDifferentiable432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p a b)
      (actualHistoryComplexBox432 (actualHistUniformContourWidth432 J κmin row)):=by
  apply actualEllSymbolDifferentiableOn432 steps row hRow.rootPos hRow.rootOrdered
  intro p hp
  obtain ⟨hw,hw',hD⟩:=actualDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  have hMod:=actualDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hpM:p∈actualHistoryComplexBox432 (actualHistUniformModifiedWidth432 J κmin row.σfine):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  refine ⟨(hMod.2 p hpM).1,?_⟩
  intro t ht
  have h:0<actualHistUniformContourDetLower432 row/2:=by
    unfold actualHistUniformContourDetLower432
    have hm:=hRow.rootPos
    positivity
  exact norm_pos_iff.mp (h.trans_le ((actualDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow t).2.2 p hp))

theorem actualDiagonalHistoryUniformEllEntryBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformContourWidth432 J κmin row))
    (a b:HistTwo):
    ‖actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p a b‖≤
      actualHistUniformEllCap432 J κmin row:=by
  rw [actualEllSymbolLiteralIntegral432]
  have hNorm : ∀t∈Set.uIoc (0:ℝ) 1, ‖actualEllComplexIntegrand432 steps row a b (p,(t:ℂ))‖≤actualHistUniformEllCap432 J κmin row := by
    intro t _
    exact actualDiagonalHistoryUniformEllIntegrandBound432 J steps hA hJ κmin hmin hκ row hRow p hp t a b
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hNorm


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformEllEntryBound432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformEllDifferentiable432

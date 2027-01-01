import ActualOrdinaryBareEllIntegral432
import ActualHistoryUniformEllIntegrandBound432

/-! Uniform actual bare ell analytic strip and bound, with
actual contour determinant and common physical spectral choice. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Interval

def actualBareUniformContourInvCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (max (actualBareUniformContourEntryCap432 J κmin row) 1)^(Fintype.card HistTwo)/
      (actualHistUniformContourDetLower432 row/2)

def actualBareUniformEllCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (actualHistUniformContourPointCap432 row+1)*
    actualBareUniformContourInvCap432 J κmin row*(row.fineRoot.upper/2)

theorem actualOrdinaryBareUniformEllIntegrandBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformContourWidth432 J κmin row))
    (t:ℝ)(a b:HistTwo):
    ‖actualBareEllComplexIntegrand432 steps row a b (p,(t:ℂ))‖≤
      actualBareUniformEllCap432 J κmin row:=by
  obtain ⟨hw,hw',hD⟩:=actualOrdinaryBareUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow t
  have wMod:= (actualOrdinaryBareUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg).1
  have hpM:p∈actualHistoryComplexBox432 (actualBareUniformModifiedWidth432 J κmin row.σfine):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hCap:0≤actualBareUniformContourEntryCap432 J κmin row:=by
    unfold actualBareUniformContourEntryCap432 actualHistUniformContourPointCap432 actualBareUniformModifiedEntryUpper432
    have hm:=hRow.rootPos
    have hM:=hm.trans_le hRow.rootOrdered
    have hc:=hRow.cdPos
    positivity
  have hd:0<actualHistUniformContourDetLower432 row/2:=by
    unfold actualHistUniformContourDetLower432
    have hm:=hRow.rootPos
    positivity
  have hI:=actualHistoryMatrixInverseEntryBound432 (actualBareEllContourMatrix432 steps row p t) _ _ hCap hd (hD p hp)
    (actualOrdinaryBareUniformContourEntryUpper432 J steps hA hJ κmin hmin hκ row hRow p hpM t) a b
  have hIcap:0≤actualBareUniformContourInvCap432 J κmin row:=(norm_nonneg _).trans hI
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
    ((actualBareEllContourMatrix432 steps row p t)⁻¹ a b)*
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖≤_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,abs_of_nonneg (by positivity),Complex.norm_exp,he,Real.exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hS' hI (norm_nonneg _) (by linarith)) (by positivity)

theorem actualOrdinaryBareUniformEllDifferentiable432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b)
      (actualHistoryComplexBox432 (actualBareUniformContourWidth432 J κmin row)):=by
  apply actualBareEllSymbolDifferentiableOn432 steps row hRow.rootPos hRow.rootOrdered
  intro p hp
  obtain ⟨hw,hw',hD⟩:=actualOrdinaryBareUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  have hMod:=actualOrdinaryBareUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hpM:p∈actualHistoryComplexBox432 (actualBareUniformModifiedWidth432 J κmin row.σfine):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  refine ⟨(hMod.2 p hpM).1,?_⟩
  intro t ht
  have h:0<actualHistUniformContourDetLower432 row/2:=by
    unfold actualHistUniformContourDetLower432
    have hm:=hRow.rootPos
    positivity
  exact norm_pos_iff.mp (h.trans_le ((actualOrdinaryBareUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow t).2.2 p hp))

theorem actualOrdinaryBareUniformEllEntryBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformContourWidth432 J κmin row))
    (a b:HistTwo):
    ‖actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b‖≤
      actualBareUniformEllCap432 J κmin row:=by
  rw [actualBareEllSymbolLiteralIntegral432]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t=>actualBareEllComplexIntegrand432 steps row a b (p,(t:ℂ)))
    (a:=0)(b:=1)(C:=actualBareUniformEllCap432 J κmin row)
    (fun t _=>actualOrdinaryBareUniformEllIntegrandBound432 J steps hA hJ κmin hmin hκ row hRow p hp t a b)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformEllEntryBound432

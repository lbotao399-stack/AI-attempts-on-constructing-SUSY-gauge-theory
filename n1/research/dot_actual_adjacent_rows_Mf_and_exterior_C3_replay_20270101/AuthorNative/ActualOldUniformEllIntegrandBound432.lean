import ActualOldUniformContourDet432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Interval
def actualOldHistUniformContourInvCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (max (actualOldHistUniformContourEntryCap432 J κmin row) 1)^(Fintype.card HistTwo)/
      (actualOldHistUniformContourDetLower432 row/2)

def actualOldHistUniformEllCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (actualOldHistUniformContourPointCap432 row+1)*
    actualOldHistUniformContourInvCap432 J κmin row*(row.fineRoot.upper/2)

theorem actualOldContourSqrtExpNormSquare432 (z:ℂ)(hz:z≠0):
    ‖Complex.exp (Complex.log z/2)‖^2=‖z‖:=by
  rw [Complex.norm_exp]
  have he:((Complex.log z)/2).re=Real.log ‖z‖/2:=by
    simp [Complex.div_re,Complex.normSq,Complex.log_re] <;> ring
  rw [he,pow_two,←Real.exp_add]
  convert Real.exp_log (norm_pos_iff.mpr hz) using 1 <;> ring

theorem actualOldDiagonalHistoryUniformEllIntegrandBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformContourWidth432 J κmin row))
    (t:ℝ)(a b:HistTwo):
    ‖actualOldEllComplexIntegrand432 steps row a b (p,(t:ℂ))‖≤
      actualOldHistUniformEllCap432 J κmin row:=by
  obtain ⟨hw,hw',hD⟩:=actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow t
  have wMod:= (actualOldDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg).1
  have hpM:p∈actualHistoryComplexBox432 (actualOldHistUniformModifiedWidth432 J κmin row.σfine):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  have hCap:0≤actualOldHistUniformContourEntryCap432 J κmin row:=by
    unfold actualOldHistUniformContourEntryCap432 actualOldHistUniformContourPointCap432 actualOldHistUniformModifiedEntryUpper432
    have hm:=hRow.rootPos
    have hM:=hm.trans_le hRow.rootOrdered
    have hc:=hRow.cdPos
    have hE:=actualOldHistUniformModifiedInvLowerPositive432 J κmin hmin
    unfold actualOldHistUniformModifiedInvDetLower432
    positivity
  have hd:0<actualOldHistUniformContourDetLower432 row/2:=by
    unfold actualOldHistUniformContourDetLower432
    have hm:=hRow.rootPos
    positivity
  have hI:=actualHistoryMatrixInverseEntryBound432 (actualOldEllContourMatrix432 steps row p t) _ _ hCap hd (hD p hp)
    (actualOldDiagonalHistoryUniformContourEntryUpper432 J steps hA hJ κmin hmin hκ row hRow p hpM t) a b
  have hIcap:0≤actualOldHistUniformContourInvCap432 J κmin row:=(norm_nonneg _).trans hI
  have hz:actualEllContourPoint432 row t≠0:=by
    intro h
    have hZ:=actualEllContourPointRePositive432 row hRow.rootPos hRow.rootOrdered t
    rw [h] at hZ
    simp at hZ
  have hZ:=actualOldHistUniformContourPointUpper432 row hRow.rootPos hRow.rootOrdered t
  have hS:=actualOldContourSqrtExpNormSquare432 _ hz
  have hCz:0≤actualOldHistUniformContourPointCap432 row:=(norm_nonneg _).trans hZ
  have hS' : ‖Complex.exp (Complex.log (actualEllContourPoint432 row t)/2)‖≤
      actualOldHistUniformContourPointCap432 row+1:=by
    nlinarith [sq_nonneg (‖Complex.exp (Complex.log (actualEllContourPoint432 row t)/2)‖-1)]
  have hU:0≤row.fineRoot.upper:=hRow.rootPos.le.trans hRow.rootOrdered
  have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  change ‖Complex.exp (Complex.log (actualEllContourPoint432 row t)/2)*
    ((actualOldEllContourMatrix432 steps row p t)⁻¹ a b)*
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖≤_
  have hpNorm:‖Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖=1:=by rw [Complex.norm_exp,he,Real.exp_zero]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hpNorm,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hS' hI (norm_nonneg _) (by linarith)) (by positivity)

theorem actualOldDiagonalHistoryUniformEllDifferentiable432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b)
      (actualHistoryComplexBox432 (actualOldHistUniformContourWidth432 J κmin row)):=by
  apply actualOldEllSymbolDifferentiableOn432 steps row hRow.rootPos hRow.rootOrdered
  intro p hp
  obtain ⟨hw,hw',hD⟩:=actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  have hMod:=actualOldDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hpM:p∈actualHistoryComplexBox432 (actualOldHistUniformModifiedWidth432 J κmin row.σfine):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  refine ⟨(hMod.2 p hpM).1,?_⟩
  intro t ht
  have h:0<actualOldHistUniformContourDetLower432 row/2:=by
    unfold actualOldHistUniformContourDetLower432
    have hm:=hRow.rootPos
    positivity
  exact norm_pos_iff.mp (h.trans_le ((actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow t).2.2 p hp))

theorem actualOldDiagonalHistoryUniformEllEntryBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformContourWidth432 J κmin row))
    (a b:HistTwo):
    ‖actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b‖≤
      actualOldHistUniformEllCap432 J κmin row:=by
  rw [actualOldEllSymbolLiteralIntegral432]
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t=>actualOldEllComplexIntegrand432 steps row a b (p,(t:ℂ)))
    (a:=0) (b:=1) (C:=actualOldHistUniformEllCap432 J κmin row)
    (fun t _=>actualOldDiagonalHistoryUniformEllIntegrandBound432 J steps hA hJ κmin hmin hκ row hRow p hp t a b))


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformEllEntryBound432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformEllDifferentiable432

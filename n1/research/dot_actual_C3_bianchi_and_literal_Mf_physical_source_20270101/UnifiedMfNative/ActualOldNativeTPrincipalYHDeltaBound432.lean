import ActualOldNativeMfAliasProductBound432

/-! Exact corrected principal scalar Y and HDelta; outgoing
regular Hscalar/Ghat and incoming lower denominators are the
actual old/new history metrics. No cumulative rem substitution. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeTPrincipalYBound432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(B U v:ℝ)(hB:0≤B)(hU:0≤U)(hv:0<v)
    (hb:‖histLocalBoxPower step (histScale step.L p)‖≤B)
    (hb':‖histLocalBoxPower step (-(histScale step.L p))‖≤B)
    (hOut:‖actualRegularHscalar (actualOrdinaryPoleStep S step) p‖≤U)
    (hIn:v≤‖actualRegularHscalar S (histScale step.L p)‖):
    ‖actualY0Regular S step p‖≤B^2*U/v:=by
  unfold actualY0Regular
  rw [norm_div,norm_mul,norm_mul]
  calc
    _≤B^2*U/‖actualRegularHscalar S (histScale step.L p)‖:=
      div_le_div_of_nonneg_right
        ((mul_le_mul (mul_le_mul hb hb' (norm_nonneg _) hB) hOut (norm_nonneg _) (by positivity)).trans_eq (by ring))
        (norm_nonneg _)
    _≤_:=div_le_div_of_nonneg_left (by positivity) hv hIn

theorem actualOldNativeTPrincipalHDeltaBound432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(H R A G g:ℝ)(hH:0≤H)(hR:0≤R)(hA:0≤A)(hG:0≤G)(hg:0<g)
    (hh:∀I,‖actualRegularHentry S (histScale step.L p) I‖≤H)
    (hr:∀i,‖histOneStepRemainder S step p i‖≤R)
    (ha:∀i,‖histOneStepNumerator S step p i‖≤A)
    (hGu:∀i,‖(actualOrdinaryPoleStep S step).Ghat p i‖≤G)
    (hGl:∀i,g≤‖(actualOrdinaryPoleStep S step).Ghat p i‖)
    (i j:HistTwo):
    ‖actualHDelta S step p i j‖≤4*H*(R*G+A*R)/g^2:=by
  unfold actualHDelta
  rw [Matrix.diagonal_apply]
  split
  · rename_i hij
    subst i
    unfold actualHDeltaEntry
    rw [norm_mul]
    let O:=actualOrdinaryPoleStep S step
    let f:=fun i j:Fin 4=>
      if i<j then (histOneStepRemainder S step p i*O.Ghat p j+
       histOneStepNumerator S step p i*histOneStepRemainder S step p j)/(O.Ghat p i*O.Ghat p j) else 0
    have hF:∀i j,‖f i j‖≤(R*G+A*R)/g^2:=by
      intro i j
      unfold f
      split
      · rw [norm_div,norm_mul]
        have hnum:‖histOneStepRemainder S step p i*O.Ghat p j+
          histOneStepNumerator S step p i*histOneStepRemainder S step p j‖≤R*G+A*R:=by
          apply (norm_add_le _ _).trans
          rw [norm_mul,norm_mul]
          exact add_le_add (mul_le_mul (hr i) (hGu j) (norm_nonneg _) hR)
            (mul_le_mul (ha i) (hr j) (norm_nonneg _) hA)
        calc
          _≤(R*G+A*R)/(‖O.Ghat p i‖*‖O.Ghat p j‖):=
            div_le_div_of_nonneg_right hnum (by positivity)
          _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by simpa [pow_two] using mul_le_mul (hGl i) (hGl j) hg.le (norm_nonneg _))
      · rw [norm_zero];positivity
    have hsum:‖∑i∈j.val,∑k∈j.val,f i k‖≤4*((R*G+A*R)/g^2):=by
      calc
        _≤∑i∈j.val,‖∑k∈j.val,f i k‖:=norm_sum_le _ _
        _≤∑i∈j.val,∑k∈j.val,‖f i k‖:=Finset.sum_le_sum fun _ _=>norm_sum_le _ _
        _≤∑i∈j.val,∑_k∈j.val,(R*G+A*R)/g^2:=Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun k _=>hF i k
        _=_:=by simp [j.property,nsmul_eq_mul];ring
    exact (mul_le_mul (hh j) hsum (norm_nonneg _) hH).trans_eq (by ring)
  · rw [norm_zero];positivity

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTPrincipalYBound432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTPrincipalHDeltaBound432

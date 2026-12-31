import ActualOrdinaryA0MeromorphicSplit432

/-! Literal stationary rows of original (8.15) on actual physical
one-step aliases. Meromorphic domain only; actual native regular
A0 extends the result at harmonic via its separate exact formulas.
The physical L^4 fine inner product is recorded in the first row. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualA0FilterQ432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(i:Fin 4):
    histFilter step.L step.J (histAliasMomentum step.L p l) i*
      histQ (histAliasMomentum step.L p l) i=
    histLocalBoxPower step (histAliasMomentum step.L p l)*histQ p i:=by
  unfold histFilter histLocalBoxPower
  rw [mul_assoc,mul_comm (histLine step.L _ i),actualA0AliasChain432 step.L step.hL]

theorem actualA0FilterStarQstar432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(i:Fin 4):
    histFilterStar step.L step.J (histAliasMomentum step.L p l) i*
      histQstar (histAliasMomentum step.L p l) i=
    histLocalBoxPower step (-(histAliasMomentum step.L p l))*histQstar p i:=by
  unfold histFilterStar histFilter histLocalBoxPower
  rw [mul_assoc,mul_comm (histLine step.L _ i),actualA0AliasStarChain432 step.L step.hL]

/-- Physical fine stationary row, with true alias volume L^4. -/
theorem actualA0FineStationary432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hG:∀i,S.Gmer (histAliasMomentum step.L p l) i≠0)
    (hr:actualHistoryMerRho432 S (histAliasMomentum step.L p l)≠0)
    (hro:actualHistoryMerRho432 (actualOrdinaryPoleStep S step) p≠0)
    (i j:Fin 4):
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    (step.L:ℂ)^4*(∑r:Fin 4,actualHistRankOneK432 S k i r*
      actualA0MerSplit432 S step p l r j)=
    histFilterStar step.L step.J k i*actualHistRankOneK432 O p i j:=by
  classical
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hterm (r:Fin 4):
      actualHistRankOneK432 S k i r*actualA0MerSplit432 S step p l r j=
      (if i=r then 1 else 0)*
        (histFilterStar step.L step.J k r*actualHistRankOneK432 O p r j/(step.L:ℂ)^4)-
      (histQ k i/S.Gmer k i/actualHistoryMerRho432 S k*
        histLocalBoxPower step (-k)/(step.L:ℂ)^4)*
        (histQstar p r*actualHistRankOneK432 O p r j)+
      (actualHistRankOneK432 S k i r*histQ k r)*
        (actualA0MerWeight432 S step p l*actualA0MerLambda432 O p j):=by
    change actualHistRankOneK432 S k i r *
      (S.Gmer k r*histFilterStar step.L step.J k r/(step.L:ℂ)^4*
        actualHistRankOneK432 O p r j + histQ k r*actualA0MerWeight432 S step p l*
        actualA0MerLambda432 O p j) = _
    calc
      _ = (actualHistRankOneK432 S k i r * S.Gmer k r) *
        (histFilterStar step.L step.J k r*actualHistRankOneK432 O p r j/(step.L:ℂ)^4) +
        (actualHistRankOneK432 S k i r*histQ k r)*
        (actualA0MerWeight432 S step p l*actualA0MerLambda432 O p j) := by ring
      _ = _ := by
        rw [actualHistRankOneKG432 S k hG i r]
        have hq : histFilterStar step.L step.J k r*histQstar k r =
          histLocalBoxPower step (-k)*histQstar p r :=
          actualA0FilterStarQstar432 step p l r
        calc
          _ = (if i=r then 1 else 0) *
            (histFilterStar step.L step.J k r*actualHistRankOneK432 O p r j/(step.L:ℂ)^4) -
            (histQ k i/S.Gmer k i/actualHistoryMerRho432 S k/(step.L:ℂ)^4) *
            ((histFilterStar step.L step.J k r*histQstar k r)*actualHistRankOneK432 O p r j) +
            (actualHistRankOneK432 S k i r*histQ k r)*
              (actualA0MerWeight432 S step p l*actualA0MerLambda432 O p j) := by ring
          _ = _ := by rw [hq]; ring
  change (step.L:ℂ)^4*(∑r:Fin 4,actualHistRankOneK432 S k i r*
      actualA0MerSplit432 S step p l r j)=
    histFilterStar step.L step.J k i*actualHistRankOneK432 O p i j
  have hd : (∑r:Fin 4,(if i=r then 1 else 0)*
        (histFilterStar step.L step.J k r*actualHistRankOneK432 O p r j/(step.L:ℂ)^4)) =
    histFilterStar step.L step.J k i*actualHistRankOneK432 O p i j/(step.L:ℂ)^4 := by
    fin_cases i <;> simp [Fin.sum_univ_succ]
  rw [show (∑r:Fin 4,actualHistRankOneK432 S k i r*actualA0MerSplit432 S step p l r j)=
      ∑r:Fin 4,((if i=r then 1 else 0)*
        (histFilterStar step.L step.J k r*actualHistRankOneK432 O p r j/(step.L:ℂ)^4)-
      (histQ k i/S.Gmer k i/actualHistoryMerRho432 S k*
        histLocalBoxPower step (-k)/(step.L:ℂ)^4)*
        (histQstar p r*actualHistRankOneK432 O p r j)+
      (actualHistRankOneK432 S k i r*histQ k r)*
        (actualA0MerWeight432 S step p l*actualA0MerLambda432 O p j))
    from Finset.sum_congr rfl (fun r _=>hterm r)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hd,←Finset.mul_sum,←Finset.sum_mul,
    actualHistQstarRankOneK432 O p hro j,actualHistRankOneKQ432 S k hr i]
  field_simp [hL] <;> ring

/-- Actual full coarse covariance sum: all aliases once, one soft
noise term, and actual E_l normalization. -/
theorem actualA0CoarseStationary432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hs:S.s (histScale step.L p)≠0)
    (hG:∀i,(actualOrdinaryPoleStep S step).Gmer p i≠0)
    (hD:actualA0MerWeightDen432 S step p≠0)
    (i j:Fin 4):
    let O:=actualOrdinaryPoleStep S step
    (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
      actualA0MerSplit432 S step p l i j)=
      (if i=j then 1 else 0)-
       (step.κ:ℂ)⁻¹*actualHistRankOneK432 O p i j:=by
  classical
  let O:=actualOrdinaryPoleStep S step
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hterm (l:HistAlias step.L):
    histFilter step.L step.J (histAliasMomentum step.L p l) i*
      actualA0MerSplit432 S step p l i j=
    histFilter step.L step.J (histAliasMomentum step.L p l) i*
      histFilterStar step.L step.J (histAliasMomentum step.L p l) i*
      S.Gmer (histAliasMomentum step.L p l) i*
      (actualHistRankOneK432 O p i j/(step.L:ℂ)^4)+
    (histLocalBoxPower step (histAliasMomentum step.L p l)*
      actualA0MerWeight432 S step p l)*
      (histQ p i*actualA0MerLambda432 O p j):=by
    unfold actualA0MerSplit432
    change _=_
    rw [←actualA0AliasChain432 step.L step.hL p l i]
    simp only [histFilter,histLocalBoxPower]
    ring
  change _=_
  simp_rw [hterm,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [actualA0MerWeightSum432 S step p hD]
  have hc:=actualOrdinaryPoleStepFullCovariance432 S step p i hs
  have hcov:(∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
      histFilterStar step.L step.J (histAliasMomentum step.L p l) i*
      S.Gmer (histAliasMomentum step.L p l) i)/(step.L:ℂ)^4=
      O.Gmer p i-(step.κ:ℂ)⁻¹:=by
    change _=_
    rw [hc]
    ring
  -- Expand only the literal rank-one and lambda entries.
  -- The following calc normalizes the common scalar factors.
  calc
    _=(O.Gmer p i-(step.κ:ℂ)⁻¹)*actualHistRankOneK432 O p i j+
      histQ p i*actualA0MerLambda432 O p j:=by
      rw [←hcov]
      ring
    _=_:=by
      dsimp [O]
      unfold actualHistRankOneK432 actualA0MerLambda432
      by_cases hij:i=j
      · subst j
        simp only [if_true]
        field_simp [hG i] <;> ring
      · simp only [hij,if_false]
        field_simp [hG i,hG j] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0FineStationary432
#print axioms Step17Source.Occupied.HardTwo.actualA0CoarseStationary432

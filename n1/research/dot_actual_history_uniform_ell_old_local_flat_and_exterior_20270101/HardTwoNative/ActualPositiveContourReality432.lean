import ActualPositiveContourSpectralRoot432
import ActualHistoryModifiedReality432

/-! Actual positive contour ordinary reality: reflect the very
same normalized parameter t↦1−t. This proves real physical
Fourier coefficients without choosing another eigenbasis. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix Interval

theorem actualPositiveContourPhaseConj432 (t:ℝ):
    star (actualPositiveContourPhase432 t)=actualPositiveContourPhase432 (1-t):=by
  unfold actualPositiveContourPhase432
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [←Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofNat,Complex.ofReal_sub,Complex.ofReal_one]
  rw [show (2*Real.pi:ℂ)*Complex.I*(1-(t:ℂ))=
    (2*Real.pi:ℂ)*Complex.I+(2*Real.pi:ℂ)*(-Complex.I)*(t:ℂ) by ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]

theorem actualPositiveContourZConj432 (m M t:ℝ):
    star (actualPositiveContourZ432 m M t)=actualPositiveContourZ432 m M (1-t):=by
  simp [actualPositiveContourZ432,map_add,map_mul,actualPositiveContourPhaseConj432]

/-- Entrywise conjugate of literal positive contour evaluation,
using the actual determinant-safe resolvent on its real circle. -/
theorem actualPositiveContourRootConj432 {K:Type}[Fintype K][DecidableEq K]
    (m M:ℝ)(B C:HistMomentum→Matrix K K ℂ)(p q:HistMomentum)
    (hm:0<m)(hM:m≤M)(hB:C q=(B p).map star)
    (hUnit:∀t:ℝ,IsUnit ((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p)):
    actualPositiveContourRoot m M C q=(actualPositiveContourRoot m M B p).map star:=by
  ext a b
  let F:ℝ→ℂ:=fun t=>
    Complex.exp (Complex.log (actualPositiveContourZ432 m M t)/2)*
      (((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-C q)⁻¹ a b)*
      ((M/2:ℝ):ℂ)*actualPositiveContourPhase432 t
  let E:ℝ→ℂ:=fun t=>
    Complex.exp (Complex.log (actualPositiveContourZ432 m M t)/2)*
      (((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p)⁻¹ a b)*
      ((M/2:ℝ):ℂ)*actualPositiveContourPhase432 t
  change (∫t in (0:ℝ)..1,F t)=star (∫t in (0:ℝ)..1,E t)
  change (∫t in (0:ℝ)..1,F t)=(starRingEnd ℂ) (∫t in (0:ℝ)..1,E t)
  rw [←intervalIntegral.intervalIntegral_conj]
  have hE:∀t,(starRingEnd ℂ) (E t)=F (1-t):=by
    intro t
    have hsl:actualPositiveContourZ432 m M t∈Complex.slitPlane:=
      Complex.mem_slitPlane_iff.mpr (Or.inl (actualPositiveContourZRePositive432 m M t hm hM))
    have hlog:=Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hsl)
    have hZ : (starRingEnd ℂ) (actualPositiveContourZ432 m M t) = actualPositiveContourZ432 m M (1-t) := actualPositiveContourZConj432 m M t
    have hPhase : (starRingEnd ℂ) (actualPositiveContourPhase432 t) = actualPositiveContourPhase432 (1-t) := actualPositiveContourPhaseConj432 t
    have hMat:((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p).map star=
        (actualPositiveContourZ432 m M (1-t)) • (1:Matrix K K ℂ)-C q:=by
      ext i j
      rw [hB]
      by_cases h:i=j <;>
        simp [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,h,
          hZ]
    have hInv:=actualMatrixConjInvOfUnit432
      ((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p) (hUnit t)
    rw [hMat] at hInv
    have hEntry:star ((((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p)⁻¹) a b)=
      (((actualPositiveContourZ432 m M (1-t)) • (1:Matrix K K ℂ)-C q)⁻¹) a b:=
        congrFun (congrFun hInv a) b
    change (starRingEnd ℂ) ((((actualPositiveContourZ432 m M t) • (1:Matrix K K ℂ)-B p)⁻¹) a b) = (((actualPositiveContourZ432 m M (1-t)) • (1:Matrix K K ℂ)-C q)⁻¹) a b at hEntry
    unfold E F
    rw [map_mul,map_mul,map_mul,←Complex.exp_conj,map_div₀,←hlog,hZ,hEntry,hPhase]
    simp [Complex.conj_ofNat]
  simp_rw [hE]
  rw [intervalIntegral.integral_comp_sub_left F 1]
  norm_num

theorem actualDiagonalHistoryEllReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot (-p)=
      (actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p).map star:=by
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  have hMod:=actualHistoryModifiedHReality432 steps hOdd hL hκ0 row.σfine hRow.σnonneg p hReal
  let D:=actualEllModifiedDifference432 steps row
  have hD:D (-p)=(D p).map star:=by
    unfold D actualEllModifiedDifference432
    rw [hMod]
    ext i j
    by_cases h:i=j <;> simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,h]
  have hRoot:=actualEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  apply actualPositiveContourRootConj432 row.fineRoot.lower row.fineRoot.upper D D p (-p)
    hRow.rootPos hRow.rootOrdered hD
  intro t
  have hNo:=actualEllContourAvoidsSpectrum432 steps row hRoot p hp t
  have hU : IsUnit (algebraMap ℂ (Matrix HistTwo HistTwo ℂ) (actualEllContourPoint432 row t)-actualEllModifiedDifference432 steps row p) := (spectrum.mem_resolventSet_iff).mp (by simpa [spectrum] using hNo)
  rw [Algebra.algebraMap_eq_smul_one] at hU
  exact hU

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryEllReality432

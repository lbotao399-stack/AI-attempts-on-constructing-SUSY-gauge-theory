import ActualOldNativeFrameInsertionChordCore432
import ActualOldNativePathWeakAdjoint432
import ActualOldNativeAffineSignedWeakGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeQuaternionChord851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
/-- On the same fixed original proof gauge, a compact physical fine
insertion changes each actual stored link by at most twice the
sup norm of its direction. The relative chord is conjugated by
the original gauge at the true stored tail; no differentiation
of that proof gauge is needed. -/
theorem actualOldNativeAnnularArcWeakLink432(U:Config n)(g:Site n→SU2)
    (w:ActualFrameInput n)(s:ℝ)(hs:s∈Set.Icc (0:ℝ) 1)(e:Link n)(δ:ℝ)
    (hδ:chord (actualOldLocalGaugeField432 g U e)≤δ):
    chord (actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U (s•w)) e)≤δ+2*‖w‖:=by
  let a:Fin 3→ℝ:=fun c=>(s•w) (e,c)
  let Q:=actualFrameExpGroup a
  have hQ:chord Q≤2*‖w‖:=by
    refine (actualOldNativeFrameInsertionChord432 a).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
    intro c
    change ‖s*w (e,c)‖≤‖w‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    calc
      _≤1*‖w (e,c)‖:=mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _≤_:=by rw [one_mul];exact norm_le_pi_norm w (e,c)
  have he:actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U (s•w)) e=
      (g e.1*Q*(g e.1)⁻¹)*actualOldLocalGaugeField432 g U e:=by
    unfold actualOldLocalGaugeField432 actualOldPhysicalInsertedField432 Q a
    group
  rw [he]
  exact (nativeChordMul _ _).trans (by
    have hc : chord (g e.1 * Q * (g e.1)⁻¹) = chord Q := by
      unfold chord traceReal
      rw [fund_mul,fund_mul,Matrix.trace_mul_comm]
      have he : fundamental (g e.1)⁻¹ * (fundamental (g e.1) * fundamental Q) = fundamental Q := by
        rw [←Matrix.mul_assoc,←fund_mul,inv_mul_cancel,fund_one,Matrix.one_mul]
      rw [he]
    rw [hc]
    linarith)
theorem actualOldNativeAnnularArcWeakTransport432(U:Config n)(g:Site n→SU2)
    (w:ActualFrameInput n)(s:ℝ)(hs:s∈Set.Icc (0:ℝ) 1)
    (x:Site n)(p:List Step)(δ:ℝ)
    (hδ:0≤δ)(h:∀e∈actualRouteReads x p,chord (actualOldLocalGaugeField432 g U e)≤δ):
    chord (signedTransport (actualOldLocalGaugeField432 g
      (actualOldPhysicalInsertedField432 U (s•w))) x p)≤(δ+2*‖w‖)*p.length:=by
  let U1:=actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U (s•w))
  have hWeak:∀e∈actualRouteReads x p,chord (U1 e)≤δ+2*‖w‖:=
    fun e he=>actualOldNativeAnnularArcWeakLink432 U g w s hs e δ (h e he)
  have hFlat:signedTransport (fun _:Link n=>1) x p=1:=actualOldFlatSignedTransport432 x p
  have hPath:=actualOldNativeStoredPathChordSum432 U1 (fun _=>1) x p
  rw [hFlat] at hPath
  have hList:∀l:List (Link n),(∀e∈l,chord (U1 e)≤δ+2*‖w‖)→
      ((l.map (fun e=>actualOldNativeRelativeChord432 (U1 e) 1)).sum)≤(δ+2*‖w‖)*l.length:=by
    intro l
    induction l with
    | nil=>simp
    | cons e l ih=>
      intro h
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hh:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
      have he:actualOldNativeRelativeChord432 (U1 e) 1≤δ+2*‖w‖:=by
        simpa [actualOldNativeRelativeChord432] using h e List.mem_cons_self
      nlinarith only [he,hh]
  have hlenAux:∀(p:List Step)(x:Site n),(actualRouteReads x p).length=p.length:=by
    intro p
    induction p with
    | nil=>intro x;rfl
    | cons s p ih=>intro x;simp [actualRouteReads,ih]
  have hT:=hPath.trans (hList _ hWeak)
  rw [hlenAux] at hT
  simpa [actualOldNativeRelativeChord432,U1] using hT
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularArcWeakLink432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularArcWeakTransport432

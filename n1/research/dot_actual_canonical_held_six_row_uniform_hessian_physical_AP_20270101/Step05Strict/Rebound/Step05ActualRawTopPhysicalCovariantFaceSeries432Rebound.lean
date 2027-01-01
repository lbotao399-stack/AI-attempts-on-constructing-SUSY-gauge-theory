import Step05ActualRawTopPhysicalFaceLieSeries432Rebound

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem rawTopPhysicalLieCoeffCLM432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(k:ℕ):
    rawTopLieProjectionCLM432 (rawTopPhysicalPathCoeff432 A x
      (rawTopPhysicalFaceRoute432 i j) k)=rawTopPhysicalFaceLieCoeff432 A x i j k:=rfl

theorem rawTopPhysicalFaceLieSeriesNorm432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(i j:Fin 4):
    Summable (fun k=>‖(w:ℂ)^k • rawTopPhysicalFaceLieCoeff432 A x i j k‖):=by
  have h:=rawTopPhysicalPathSeriesNorm432 A w x (rawTopPhysicalFaceRoute432 i j)
  refine Summable.of_nonneg_of_le (fun k=>norm_nonneg _) ?_ (h.mul_left ‖rawTopLieProjectionCLM432‖)
  intro k
  have hh:rawTopLieProjectionCLM432 ((w:ℂ)^k • rawTopPhysicalPathCoeff432 A x
      (rawTopPhysicalFaceRoute432 i j) k)=
      (w:ℂ)^k • rawTopPhysicalFaceLieCoeff432 A x i j k:=by
    rw [←Complex.ofReal_pow]
    change rawTopLieProjectionCLM432 ((w^k:ℝ) • rawTopPhysicalPathCoeff432 A x
      (rawTopPhysicalFaceRoute432 i j) k)=(w^k:ℝ) • rawTopPhysicalFaceLieCoeff432 A x i j k
    rw [map_smul,rawTopPhysicalLieCoeffCLM432]
  rw [←hh]
  exact rawTopLieProjectionCLM432.le_opNorm _

theorem rawTopPhysicalRealPathStarHasSum432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step):
    HasSum (fun k=>(w:ℂ)^k • star (rawTopPhysicalPathCoeff432 A x p k))
      (star (fundamental (signedTransport (rawTopPhysicalRealFrame432 A w) x p))):=by
  simpa [star_smul,←Complex.ofReal_pow] using (rawTopPhysicalRealPathHasSum432 A w x p).star

theorem rawTopPhysicalRealPathStarNorm432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step):
    Summable (fun k=>‖(w:ℂ)^k • star (rawTopPhysicalPathCoeff432 A x p k)‖):=by
  simpa [norm_smul,norm_star] using rawTopPhysicalPathSeriesNorm432 A w x p

theorem rawTopColorCoeffFinsetSum432{α:Type*}(S:Finset α)(f:α→Mat2)(a:Fin 3):
    colorCoeff (∑ i∈S,f i) a=∑ i∈S,colorCoeff (f i) a:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [colorCoeff,traceReal]
  | @insert i S hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi,colorCoeff_add,ih]

/-- Exact physical numerical color projection of the actual
unitary transported face on the same real native chart. -/
def rawTopRealCovFaceValue432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):ℝ:=
  let U:=rawTopPhysicalRealFrame432 A w
  let W:=fundamental (signedTransport U x p)
  let K:=rawTopLieProjectionCLM432
    (fundamental (rawTopPositiveSquareGroup432 U (endSigned x p) i j))
  colorCoeff (W*K*star W) a

/-- Ordered coefficient of the same physical transported face,
all three countable power series products absolutely converge. -/
theorem rawTopRealCovFaceHasSum432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):
    HasSum (fun k=>w^k*rawTopPhysicalCovFaceCoeff432 A x p i j k a)
      (rawTopRealCovFaceValue432 A w x p i j a):=by
  let f:=fun k=> (w:ℂ)^k • rawTopPhysicalPathCoeff432 A x p k
  let g:=fun k=> (w:ℂ)^k • rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j k
  let h:=fun k=> (w:ℂ)^k • star (rawTopPhysicalPathCoeff432 A x p k)
  have nf:Summable fun k=>‖f k‖:=rawTopPhysicalPathSeriesNorm432 A w x p
  have ng:Summable fun k=>‖g k‖:=rawTopPhysicalFaceLieSeriesNorm432 A w (endSigned x p) i j
  have nh:Summable fun k=>‖h k‖:=rawTopPhysicalRealPathStarNorm432 A w x p
  have ninner:Summable fun k=>‖∑ b∈Finset.range (k+1),g b*h (k-b)‖:=by
    simp_rw [←Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun b c=>g b*h c]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm ng nh
  have hi:=hasSum_sum_range_mul_of_summable_norm ng nh
  have ho:=hasSum_sum_range_mul_of_summable_norm nf ninner
  rw [hi.tsum_eq,(rawTopPhysicalRealPathHasSum432 A w x p).tsum_eq,
    (rawTopPhysicalFaceLieSeries432 A w (endSigned x p) i j).tsum_eq,
    (rawTopPhysicalRealPathStarHasSum432 A w x p).tsum_eq] at ho
  have HH:(fun k=> ∑ a∈Finset.range (k+1),f a*
      ∑ b∈Finset.range (k-a+1),g b*h (k-a-b))=
      (fun k=>(w:ℂ)^k • (∑ a∈Finset.range (k+1),∑ b∈Finset.range (k-a+1),
        rawTopPhysicalPathCoeff432 A x p a*
        rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j b*
        star (rawTopPhysicalPathCoeff432 A x p (k-a-b)))):=by
    funext k
    simp only [Finset.mul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    dsimp [f,g,h]
    rw [smul_mul_smul_comm,smul_mul_smul_comm,←pow_add,←pow_add]
    have h1:=Finset.mem_range.mp ha
    have h2:=Finset.mem_range.mp hb
    rw [show a+(b+(k-a-b))=k by omega,mul_assoc]
  rw [HH] at ho
  have hc:=(rawTopColorCoeffCLM432 a).hasSum ho
  simpa [rawTopRealCovFaceValue432,rawTopColorCoeffCLM432,rawTopColorCoeffLinear432,
    rawTopPhysicalCovFaceCoeff432,←Complex.ofReal_pow,colorCoeff_smul,rawTopColorCoeffFinsetSum432,mul_assoc] using hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopRealCovFaceHasSum432

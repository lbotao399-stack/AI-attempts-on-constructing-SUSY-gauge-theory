import ActualNativePathCommonFieldOps432
import ActualNativeCommonPathSeriesC2Receiver432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
variable {I J K Read:Type}

/-- The fixed common independent-v,u physical envelope and genuine
local line-jet data. Every statement is on the original path family. -/
structure ActualNativeCommonFieldJetBound432
    (A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X)
    (P:ActualNativeCommonPathJetEnvelope432 A)(s:Set X):Prop where
  smooth : actualNativePathFieldC2_432 A f
  value : ∀i j p c d x,x∈s→‖f i j p x c d‖≤P.e0 i j p c d
  first : ∀i j p c d x,x∈s→∀u:X,‖u‖≤1→‖deriv (fun t:ℝ=>f i j p (x+t•u) c d) 0‖≤P.e1 i j p c d
  second : ∀i j p c d x,x∈s→∀u:X,‖u‖≤1→‖iteratedDeriv 2 (fun t:ℝ=>f i j p (x+t•u) c d) 0‖≤P.e2 i j p c d

namespace ActualNativeCommonFieldJetBound432

theorem mul {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    {f:ActualNativePathField432 A X}{g:ActualNativePathField432 B X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{Q:ActualNativeCommonPathJetEnvelope432 B}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 B g Q s):
    ActualNativeCommonFieldJetBound432 (A.mul B) (actualNativePathFieldMul432 A B f g)
      (actualNativePathCommonJetMul432 A B P Q) s:=by
  have h(x:X)(hx:x∈s)(u:X)(hu:‖u‖≤1)(i:I)(k:K)(p:(A.mul B).Path i k)(a b:Fin 3):
    ‖actualNativePathFieldMul432 A B f g i k p x a b‖≤(actualNativePathCommonJetMul432 A B P Q).e0 i k p a b∧
    ‖deriv (fun t:ℝ=>actualNativePathFieldMul432 A B f g i k p (x+t•u) a b) 0‖≤
      (actualNativePathCommonJetMul432 A B P Q).e1 i k p a b∧
    ‖iteratedDeriv 2 (fun t:ℝ=>actualNativePathFieldMul432 A B f g i k p (x+t•u) a b) 0‖≤
      (actualNativePathCommonJetMul432 A B P Q).e2 i k p a b:=by
    let l:=actualNativePathFieldLine432 A f x u
    let m:=actualNativePathFieldLine432 B g x u
    have h:=actualNativePathCommonJetMulPointwise432 A B l m
      (actualNativePathFieldLineC2_432 A f hf.smooth x u)
      (actualNativePathFieldLineC2_432 B g hg.smooth x u)
      P Q 0
      (fun i j p a b=>by simpa [l,actualNativePathFieldLine432] using hf.value i j p a b x hx)
      (fun i j p a b=>by simpa [m,actualNativePathFieldLine432] using hg.value i j p a b x hx)
      (fun i j p a b=>hf.first i j p a b x hx u hu)
      (fun i j p a b=>hg.first i j p a b x hx u hu)
      (fun i j p a b=>hf.second i j p a b x hx u hu)
      (fun i j p a b=>hg.second i j p a b x hx u hu) i k p a b
    simpa only [l,m,actualNativePathFieldLine432,actualNativePathLineMul432,actualNativePathFieldMul432,
      actualNativePathLineD1_432,actualNativePathLineD2_432,actualNativePathWithCoeff432,zero_smul,add_zero] using h
  exact ⟨actualNativePathFieldMulC2_432 A B f g hf.smooth hg.smooth,
    fun i k p a b x hx=>(h x hx 0 (by simp) i k p a b).1,
    fun i k p a b x hx u hu=>(h x hx u hu i k p a b).2.1,
    fun i k p a b x hx u hu=>(h x hx u hu i k p a b).2.2⟩
theorem pow [DecidableEq I]{A:ActualCountableColorPath I I Read}{f:ActualNativePathField432 A X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{s:Set X}
    (hf:ActualNativeCommonFieldJetBound432 A f P s):
    ∀k,ActualNativeCommonFieldJetBound432 (A.pow k) (actualNativePathFieldPow432 A f k)
      (actualNativePathPowCommonJetEnvelope432 A P k) s:=by
  intro k
  induction k with
  | zero =>
    constructor
    · exact actualNativePathFieldPowC2_432 A f hf.smooth 0
    · intro i j p a b x hx
      dsimp only [actualNativePathFieldPow432,actualNativePathPowCommonJetEnvelope432,actualNativePathOneEnvelope432]
      by_cases h:i=j <;> by_cases h':a=b <;> simp [h,h',Matrix.one_apply]
    · intro i j p a b x hx u hu
      dsimp only [actualNativePathFieldPow432,actualNativePathPowCommonJetEnvelope432,actualNativePathOneEnvelope432]
      simp
    · intro i j p a b x hx u hu
      dsimp only [actualNativePathFieldPow432,actualNativePathPowCommonJetEnvelope432,actualNativePathOneEnvelope432]
      simp [iteratedDeriv_const]
  | succ k ih =>
    exact hf.mul ih

theorem series (A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)(f:∀k,ActualNativePathField432 (A k) X)
    (E:∀k,ActualNativeCommonPathJetEnvelope432 (A k))(s:Set X)
    (hf:∀k,ActualNativeCommonFieldJetBound432 (A k) (f k) (E k) s):
    ActualNativeCommonFieldJetBound432 (ActualCountableColorPath.series c A) (actualNativePathFieldSeries432 A c f)
      (actualNativePathSeriesCommonEnvelope432 A c E) s:=by
  have h(x:X)(hx:x∈s)(u:X)(hu:‖u‖≤1)(i:I)(j:J)(p:(ActualCountableColorPath.series c A).Path i j)(a b:Fin 3):
    ‖actualNativePathFieldSeries432 A c f i j p x a b‖≤(actualNativePathSeriesCommonEnvelope432 A c E).e0 i j p a b∧
    ‖deriv (fun t:ℝ=>actualNativePathFieldSeries432 A c f i j p (x+t•u) a b) 0‖≤
      (actualNativePathSeriesCommonEnvelope432 A c E).e1 i j p a b∧
    ‖iteratedDeriv 2 (fun t:ℝ=>actualNativePathFieldSeries432 A c f i j p (x+t•u) a b) 0‖≤
      (actualNativePathSeriesCommonEnvelope432 A c E).e2 i j p a b:=by
    let l:=fun k=>actualNativePathFieldLine432 (A k) (f k) x u
    have h:=actualNativePathCommonJetSeriesPointwise432 A c l E 0
      (fun k i j p a b=>by simpa [l,actualNativePathFieldLine432] using (hf k).value i j p a b x hx)
      (fun k i j p a b=>(hf k).first i j p a b x hx u hu)
      (fun k i j p a b=>(hf k).second i j p a b x hx u hu) i j p a b
    simpa only [l,actualNativePathFieldLine432,actualNativePathLineSeries432,actualNativePathFieldSeries432,
      actualNativePathLineD1_432,actualNativePathLineD2_432,actualNativePathWithCoeff432,zero_smul,add_zero] using h
  exact ⟨actualNativePathFieldSeriesC2_432 A c f (fun k=>(hf k).smooth),
    fun i j p a b x hx=>(h x hx 0 (by simp) i j p a b).1,
    fun i j p a b x hx u hu=>(h x hx u hu i j p a b).2.1,
    fun i j p a b x hx u hu=>(h x hx u hu i j p a b).2.2⟩

end ActualNativeCommonFieldJetBound432
#print axioms ActualNativeCommonFieldJetBound432.mul
#print axioms ActualNativeCommonFieldJetBound432.pow
#print axioms ActualNativeCommonFieldJetBound432.series
end
end Step17Source.Occupied.Marked

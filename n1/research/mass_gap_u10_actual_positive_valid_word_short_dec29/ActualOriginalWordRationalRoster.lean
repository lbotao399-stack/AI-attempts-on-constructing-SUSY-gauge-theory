import XuGap.ActualCommonRNTrueWordGenerated
import XuGap.ActualCommonRNPrimitiveRoster
import Mathlib.Topology.Sequences
noncomputable section
open Set Filter Topology
namespace XuGap
def actualRNWordExprCode:ActualRNWordExpression→ℕ
  | .word n=>Nat.pair 0 n
  | .add a b=>Nat.pair 1 (Nat.pair (actualRNWordExprCode a) (actualRNWordExprCode b))
  | .scale c a=>Nat.pair 2 (Nat.pair (Encodable.encode c) (actualRNWordExprCode a))
theorem actualRNWordExprCode_inj:Function.Injective actualRNWordExprCode:=by
  intro x y h
  induction x generalizing y <;> cases y <;> simp [actualRNWordExprCode,Nat.pair_eq_pair] at h ⊢
  all_goals try omega
  all_goals try aesop
noncomputable instance : Encodable ActualRNWordExpression :=
  Encodable.ofInj actualRNWordExprCode actualRNWordExprCode_inj
def actualRNWordExprEnum (n:ℕ):ActualRNWordExpression:=(Encodable.decode n).getD (.word 0)
theorem actualRNWordExprEnum_encode (e:ActualRNWordExpression):
    actualRNWordExprEnum (Encodable.encode e)=e:=by simp [actualRNWordExprEnum,Encodable.encodek]
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (v:ℕ→H)
def actualRNWordExprEval : ActualRNWordExpression→H
  | .word n=>v n
  | .add a b=>actualRNWordExprEval a+actualRNWordExprEval b
  | .scale c a=>actualRatComplex c•actualRNWordExprEval a
/-- Rational expressions in the original physical word vectors are
actually dense whenever their ordinary complex span is dense. -/
theorem actualRNWordExprEval_dense (hV:Dense (↑(Submodule.span ℂ (range v)):Set H)):
    DenseRange (actualRNWordExprEval v):=by
  let W:=range (actualRNWordExprEval v)
  let C:=closure W
  have hA(x y:H)(hx:x∈C)(hy:y∈C):x+y∈C:=by
    obtain ⟨a,ha,hTa⟩:=mem_closure_iff_seq_limit.1 hx
    obtain ⟨b,hb,hTb⟩:=mem_closure_iff_seq_limit.1 hy
    choose u hu using ha
    choose w hw using hb
    apply mem_closure_of_tendsto (hTa.add hTb)
    exact Eventually.of_forall fun n=>⟨.add (u n) (w n),by simp [actualRNWordExprEval,hu,hw]⟩
  have hM(c:ℂ)(x:H)(hx:x∈C):c•x∈C:=by
    obtain ⟨a,ha,hTa⟩:=mem_closure_iff_seq_limit.1 hx
    choose u hu using ha
    obtain ⟨s,hs,hTs⟩:=mem_closure_iff_seq_limit.1 (actualRatComplex_dense c)
    choose t ht using hs
    apply mem_closure_of_tendsto (hTs.smul hTa)
    exact Eventually.of_forall fun n=>⟨.scale (t n) (u n),by simp [actualRNWordExprEval,ht,hu]⟩
  have hZ:0∈C:=subset_closure ⟨.scale (0,0) (.word 0),by simp [actualRNWordExprEval,actualRatComplex]⟩
  have hSub:↑(Submodule.span ℂ (range v))⊆C:=by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx=>obtain ⟨n,rfl⟩:=hx;exact subset_closure ⟨.word n,rfl⟩
    | zero=>exact hZ
    | add x y hx hy h1 h2=>exact hA x y h1 h2
    | smul c x hx h=>exact hM c x h
  intro x
  exact (isClosed_closure.closure_subset_iff.mpr hSub) (hV x)
#print axioms XuGap.actualRNWordExprCode_inj
#print axioms XuGap.actualRNWordExprEnum_encode
#print axioms XuGap.actualRNWordExprEval_dense
end XuGap

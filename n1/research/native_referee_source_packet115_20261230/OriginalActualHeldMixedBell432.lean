import OriginalActualHeldBellScore432
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Distinct ordered physical derivative occurrences. A block is the
actual sublist of coordinate/direction marks carried by one log jet.
The same mark increases one existing block or starts a singleton. -/
noncomputable section
namespace XuGap.OriginalActualHeldMixedBell432
variable {M:Type*}
def strikeMark (a:M):List (List M)→List (List (List M))
  | []=>[]
  | b::L=>((a::b)::L)::(strikeMark a L).map (List.cons b)
def partitions : List M→List (List (List M))
  | []=>[[]]
  | a::l=>(partitions l).flatMap (fun L=>([a]::L)::strikeMark a L)
def blockTerm (f:List M→ℂ) (L:List (List M)):ℂ:=(L.map f).prod
def blockSum (f:List M→ℂ) (P:List (List (List M))):ℂ:=(P.map (blockTerm f)).sum

theorem blockSum_append (f:List M→ℂ) (P Q:List (List (List M))):
    blockSum f (P++Q)=blockSum f P+blockSum f Q:=by simp [blockSum]

theorem blockSum_cons_map (f:List M→ℂ) (b:List M) (P:List (List (List M))):
    blockSum f (P.map (List.cons b))=f b*blockSum f P:=by
  induction P with
  | nil=>simp [blockSum]
  | cons L P ih=>
    change f b*blockTerm f L+blockSum f (P.map (List.cons b))=
      f b*(blockTerm f L+blockSum f P)
    rw [ih,mul_add]

theorem blockSum_step (a:M) (l:List M) (f:List M→ℂ):
    blockSum f (partitions (a::l))=
      f [a]*blockSum f (partitions l)+blockSum f ((partitions l).flatMap (strikeMark a)):=by
  rw [partitions]
  generalize partitions l=P
  induction P with
  | nil=>simp [blockSum]
  | cons L P ih=>
    rw [List.flatMap_cons,List.flatMap_cons,blockSum_append,blockSum_append]
    change (blockTerm f ([a]::L)+blockSum f (strikeMark a L))+
      blockSum f (P.flatMap (fun L=>([a]::L)::strikeMark a L))=
      f [a]*(blockTerm f L+blockSum f P)+(blockSum f (strikeMark a L)+blockSum f (P.flatMap (strikeMark a)))
    rw [ih]
    simp only [blockTerm,List.map_cons,List.prod_cons]
    ring

theorem blockTerm_derivative (F:List M→ℝ→ℂ) (x:ℝ) (a:M) (L:List (List M))
    (h:∀ b∈L,HasDerivAt (F b) (F (a::b) x) x):
    HasDerivAt (fun t=>blockTerm (fun b=>F b t) L)
      (blockSum (fun b=>F b x) (strikeMark a L)) x:=by
  induction L with
  | nil=>simpa [blockTerm,blockSum,strikeMark] using hasDerivAt_const x (1:ℂ)
  | cons b L ih=>
    have h1:=h b List.mem_cons_self
    have h2:=ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))
    have hh:=h1.mul h2
    have he:blockSum (fun c=>F c x) (strikeMark a (b::L))=
      F (a::b) x*blockTerm (fun c=>F c x) L+F b x*blockSum (fun c=>F c x) (strikeMark a L):=by
      change blockTerm (fun c=>F c x) ((a::b)::L)+blockSum (fun c=>F c x) ((strikeMark a L).map (List.cons b))=_
      rw [blockSum_cons_map]
      rfl
    rw [he]
    change HasDerivAt (fun t=>F b t*blockTerm (fun c=>F c t) L) _ x
    exact hh

theorem blockSum_derivative (F:List M→ℝ→ℂ) (x:ℝ) (a:M) (P:List (List (List M)))
    (h:∀ L∈P,∀ b∈L,HasDerivAt (F b) (F (a::b) x) x):
    HasDerivAt (fun t=>blockSum (fun b=>F b t) P)
      (blockSum (fun b=>F b x) (P.flatMap (strikeMark a))) x:=by
  induction P with
  | nil=>simpa [blockSum] using hasDerivAt_const x (0:ℂ)
  | cons L P ih=>
    have h1:=blockTerm_derivative F x a L (h L List.mem_cons_self)
    have h2:=ih (fun K hK b hb=>h K (List.mem_cons_of_mem _ hK) b hb)
    change HasDerivAt (fun t=>blockTerm (fun b=>F b t) L+blockSum (fun b=>F b t) P)
      (blockSum (fun b=>F b x) (strikeMark a L++P.flatMap (strikeMark a))) x
    rw [blockSum_append]
    exact h1.add h2

theorem actual_mixed_score_step (κ:ℂ) (F:List M→ℝ→ℂ) (x:ℝ) (a:M) (l:List M)
    (h0:HasDerivAt (F []) (F [a] x) x)
    (h:∀ L∈partitions l,∀ b∈L,HasDerivAt (F b) (F (a::b) x) x):
    HasDerivAt (fun t=>κ*Complex.exp (F [] t)*blockSum (fun b=>F b t) (partitions l))
      (κ*Complex.exp (F [] x)*blockSum (fun b=>F b x) (partitions (a::l))) x:=by
  have h1:=h0.cexp.const_mul κ
  have hB:=blockSum_derivative F x a (partitions l) h
  have hh:=h1.mul hB
  rw [blockSum_step]
  have he:κ*Complex.exp (F [] x)*(F [a] x*blockSum (fun b=>F b x) (partitions l)+
      blockSum (fun b=>F b x) ((partitions l).flatMap (strikeMark a)))=
      (κ*(Complex.exp (F [] x)*F [a] x))*blockSum (fun b=>F b x) (partitions l)+
      (κ*Complex.exp (F [] x))*blockSum (fun b=>F b x) ((partitions l).flatMap (strikeMark a)):=by ring
  rw [he]
  exact hh

end XuGap.OriginalActualHeldMixedBell432
#print axioms XuGap.OriginalActualHeldMixedBell432.blockSum_append
#print axioms XuGap.OriginalActualHeldMixedBell432.blockSum_cons_map
#print axioms XuGap.OriginalActualHeldMixedBell432.blockSum_step
#print axioms XuGap.OriginalActualHeldMixedBell432.blockTerm_derivative
#print axioms XuGap.OriginalActualHeldMixedBell432.blockSum_derivative
#print axioms XuGap.OriginalActualHeldMixedBell432.actual_mixed_score_step

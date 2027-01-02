import ActualOldNativeRatioLinearFormulaLocal432
/-! Exact original ratio label formula locality on all its ordered
vertices. The same raw selected row/offset values on the complete
predicted local row/column balls suffice; no evaluated nonzero set
or derivative-specific support is substituted. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped Matrix BigOperators
noncomputable section
variable {I G R X:Type}[Fintype G][DecidableEq G][Fintype R][PseudoMetricSpace X]
open scoped Classical

theorem actualOldNativeRatioChainFormulaLocal432(A A' E E':Matrix G G ℝ)
    (i j:G)(l:List G)
    (hA:∀p,A p j=A' p j)(hE:∀x∈l,∀p,E p x=E' p x):
    actualRatioChain A E i j l=actualRatioChain A' E' i j l:=by
  induction l generalizing i with
  | nil=>exact hA i
  | cons x xs ih=>
    simp only [actualRatioChain,hE x (List.mem_cons_self ..) i]
    rw [ih x (fun z hz p=>hE z (List.mem_cons_of_mem _ hz) p)]

theorem actualOldNativeRatioTerminalGramFormulaLocal432(w:Windows I G)(A A':Rows G R)
    (anchorR:R→X)(anchorG:G→X)(B S:ℝ)(hB:0≤B)(hS:0≤S)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)
    (i j:G)
    (hL:∀a p,dist (anchorG j) (anchorR a)≤3*B+2*S→dist (anchorG j) (anchorG p)≤2*B+2*S→A.L a p=A'.L a p):
    fullSelectedGram w A i j=fullSelectedGram w A' i j:=by
  by_cases h:2*B<dist (anchorG i) (anchorG j)
  · rw [actualOldNativeFullGramSparse432 w A anchorR anchorG B hB hA i j h,
        actualOldNativeFullGramSparse432 w A' anchorR anchorG B hB hA' i j h]
  · have hi:dist (anchorG j) (anchorG i)≤2*B+2*S:=by
      rw [dist_comm];linarith [le_of_not_gt h]
    have hj:dist (anchorG j) (anchorG j)≤2*B+2*S:=by rw [dist_self];linarith
    apply actualOldNativeRatioGramFromRawRowLocal432 w A A' anchorR anchorG B (2*B+2*S) hB hA hA' j i j hi hj
    intro a p ha hp
    exact hL a p (by linarith) hp

variable {Act:Type}[Fintype Act][DecidableEq Act]
theorem actualOldNativeRatioFullLabelFormulaLocal432
    (w:Windows I G)(A A':Rows G R)(O:NativeWindowRoster G)
    (anchorR:R→X)(anchorG:G→X)(B S:ℝ)(hB:0≤B)(hS:0≤S)
    (hO:∀i j,j∈O.patch i→dist (anchorG i) (anchorG j)≤S)
    (hA:∀a p,B<dist (anchorR a) (anchorG p)→A.L a p=0)
    (hA':∀a p,B<dist (anchorR a) (anchorG p)→A'.L a p=0)
    (β:ℂ)(g:ℝ)(loc:Act↪G)(q:RatioLabel G Act)
    (hL:∀z∈ratioFullReads loc q,∀a p,dist (anchorG z) (anchorR a)≤3*B+2*S→
      dist (anchorG z) (anchorG p)≤2*B+2*S→A.L a p=A'.L a p)
    (hf:∀z∈ratioFullReads loc q,∀a,dist (anchorG z) (anchorR a)≤3*B+2*S→A.f a=A'.f a):
    ratioCoefficient (fullSelectedGram w A) O (fullSelectedSource w A) β g loc q=
      ratioCoefficient (fullSelectedGram w A') O (fullSelectedSource w A') β g loc q:=by
  cases q with
  | linear i=>
    simp only [ratioCoefficient]
    have hi:loc i∈ratioFullReads loc (.linear i):=by simp [ratioFullReads]
    rw [actualOldNativeRatioLinearFromRawRowLocal432 w A A' O anchorR anchorG B S hB hS hO hA hA' (loc i)
      (fun a p ha hp=>hL _ hi a p (by linarith) (by linarith))
      (fun a ha=>hf _ hi a (by linarith))]
  | quadratic i j x xs=>
    simp only [ratioCoefficient]
    have hj:loc j∈ratioFullReads loc (.quadratic i j x xs):=by simp [ratioFullReads]
    have h:
        actualRatioChain (fullSelectedGram w A) (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1)
          (loc i) (loc j) (x::xs)=
        actualRatioChain (fullSelectedGram w A') (fullSelectedGram w A'*actualSymCovariance (fullSelectedGram w A') O-1)
          (loc i) (loc j) (x::xs):=by
      apply actualOldNativeRatioChainFormulaLocal432
      · intro p
        exact actualOldNativeRatioTerminalGramFormulaLocal432 w A A' anchorR anchorG B S hB hS hA hA' p (loc j)
          (fun a x ha hx=>hL _ hj a x ha hx)
      · intro z hz p
        have hz':z∈ratioFullReads loc (.quadratic i j x xs):=by
          unfold ratioFullReads
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
        exact actualOldNativeRatioEFromRawRowLocal432 w A A' O anchorR anchorG B S hB hS hO hA hA' p z
          (fun a x ha hx=>hL _ hz' a x ha hx)
    rw [h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioChainFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioFullLabelFormulaLocal432

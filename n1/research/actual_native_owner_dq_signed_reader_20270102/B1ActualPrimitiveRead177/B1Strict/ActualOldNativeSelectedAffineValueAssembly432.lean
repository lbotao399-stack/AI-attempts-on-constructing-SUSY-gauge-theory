import ActualOldNativeSelectedGramBindingUnified432
/-! Exact selected affine row value assembly on literal determining
column support. No physical read equality assumed here; caller pays
actual raw row/offset/frozen values and structural outside zero. -/
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19
open scoped BigOperators
noncomputable section
variable {G R:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeSelectedAffineValueAssembly432(A A':Rows G R)(r:R)(C:Finset G)(sel:Bool)
    (L L':G→ℝ)(f f':ℝ)(af af':G→ℝ)
    (hL:∀q,A.L r q=if sel then L q else 0)(hL':∀q,A'.L r q=if sel then L' q else 0)
    (hf:A.f r=if sel then f+∑q,L q*af q else 0)(hf':A'.f r=if sel then f'+∑q,L' q*af' q else 0)
    (hLocal:sel=true→∀q∈C,L q=L' q)(hFrozen:∀q∈C,af q=af' q)
    (hFar:∀q∉C,A.L r q=0∧A'.L r q=0)(hOffset:f=f'):
    (∀q,A.L r q=A'.L r q)∧A.f r=A'.f r:=by
  by_cases hsel:sel=true
  · have hraw:∀q,L q=L' q:=by
      intro q
      by_cases hq:q∈C
      · exact hLocal hsel q hq
      · obtain ⟨h0,h1⟩:=hFar q hq
        rw [hL,if_pos hsel] at h0
        rw [hL',if_pos hsel] at h1
        rw [h0,h1]
    constructor
    · intro q; simp [hL q,hL' q,hraw q,hsel]
    · rw [hf,hf'];simp only [hsel,if_true,hOffset]
      apply congrArg (fun x=>f'+x)
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq:q∈C
      · rw [hraw q,hFrozen q hq]
      · obtain ⟨h0,h1⟩:=hFar q hq
        rw [hL,if_pos hsel] at h0
        rw [hL',if_pos hsel] at h1
        rw [h0,h1,zero_mul,zero_mul]
  · constructor
    · intro q; simp [hL q,hL' q,hsel]
    · simp [hf,hf',hsel]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedAffineValueAssembly432

import XuGap.ActualStationaryFundamentalPath944

/-! Literal common lifted local chart for the original fundamental
ordered path on two DIFFERENT physical periods. Only successive vertices
and actual signed links on this finite path are required to agree.
Retain fundamental seam correction before predictor/eligibility reads;
no global A/P equivalence. -/
namespace XuGap.ActualStationaryFundamentalLocalChart944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryPathQueryRead948
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m] {X:Type}

def pathEnd (next:X→Step→X):X→List Step→X
 | x,[]=>x
 | x,s::l=>pathEnd next (next x s) l

def alignedLocal (next:X→Step→X) (f:X→FlatSite n) (h:X→FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2):X→List Step→Prop
 | _,[]=>True
 | x,s::l=>
    f (next x s)=torusShift n (f x) (stepVector s) ∧
    h (next x s)=torusShift m (h x) (stepVector s) ∧
    fundamentalStep A (f x) s=g x*fundamentalStep B (h x) s*(g (next x s))⁻¹ ∧
    alignedLocal next f h A B g (next x s) l

theorem fundamental_path_chart (next:X→Step→X) (f:X→FlatSite n) (h:X→FlatSite m)
    (A:Config n) (B:Config m) (g:X→SU2) (x:X) (l:List Step)
    (hc:alignedLocal next f h A B g x l):
    fundamentalPath A (f x) l=g x*fundamentalPath B (h x) l*(g (pathEnd next x l))⁻¹:=by
  induction l generalizing x with
  | nil=>simp [fundamentalPath,pathProduct,pathEnd]
  | cons s l ih=>
    rcases hc with ⟨hf,hh,hstep,ht⟩
    unfold fundamentalPath
    simp only [pathProduct,pathEnd]
    rw [←hf,←hh,hstep]
    have hi:=ih (next x s) ht
    unfold fundamentalPath at hi
    rw [hi]
    group

end
end XuGap.ActualStationaryFundamentalLocalChart944
#print axioms XuGap.ActualStationaryFundamentalLocalChart944.fundamental_path_chart

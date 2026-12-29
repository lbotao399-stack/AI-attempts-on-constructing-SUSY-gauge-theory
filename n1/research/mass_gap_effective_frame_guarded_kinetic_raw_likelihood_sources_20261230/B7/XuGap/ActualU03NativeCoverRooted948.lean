import XuGap.ActualU03NativeConnectedCoverCard948
import XuGap.OriginalShortRootedPacking851

/-! Bind the exact previously verified positive rooted child majorant
to the literal actual native b-cover of each complete physical
component. The coefficient hit premise remains the actual primary
integrated source; no chosen independent activity or volume factor. -/
namespace XuGap.ActualU03NativeCoverRooted948
open scoped BigOperators
open XuGap.ActualNativeTorusWeight XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.NativeSchwartz
variable {n:ℕ}
variable {L:Type*}[Fintype L]

noncomputable section

theorem actual_native_cover_tree
    (b:ℕ)(support cover:L→Finset (Site n))
    (hcover:∀ l,support l⊆(cover l).biUnion fun x=>actualSiteBall b x)
    (w:L→ℝ)(hw:∀ l,0≤w l)(B a:ℝ)(ha:0≤a)(hB:0≤B)
    (hSmall:((2*b+1:ℕ)^4:ℝ)*B≤a)
    (hHit:∀ x,(∑ l:L,if x∈support l then w l*Real.exp (a*(cover l).card) else 0)≤B):
    ∀ h l,originalShortRootTreeMajorant851 w support h l≤w l*Real.exp (a*(cover l).card):=by
  apply originalShortRootTreeBound851 w hw support (fun l=>(cover l).card)
    (fun _=>by positivity) ((2*b+1:ℕ)^4) a B ha hB ?_ hSmall hHit
  intro l
  have hh:=actual_cover_card b (cover l) (support l) (hcover l)
  have hc : (support l).card≤(2*b+1)^4*(cover l).card:=by simpa only [Nat.mul_comm] using hh
  change ((support l).card:ℝ) ≤ ((2*b+1:ℕ):ℝ)^4*((cover l).card:ℝ)
  exact_mod_cast hc

end
end XuGap.ActualU03NativeCoverRooted948
#print axioms XuGap.ActualU03NativeCoverRooted948.actual_native_cover_tree

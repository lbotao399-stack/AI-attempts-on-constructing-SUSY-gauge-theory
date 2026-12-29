import XuGap.NativeGWActualPairFrame947
import XuGap.NativePairSafeMass947
import XuGap.NativePairTorusCount947
import XuGap.NativePairProfileRead947
namespace XuGap.NativeGWActualPairRoster947
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
open XuGap.NativeGWActualPairFrame947 XuGap.NativeGWActualPairedKernel947
open XuGap.NativeGWActualAntiunitary947 XuGap.NativeActualEucFieldCore947
open XuGap.NativeActualPairSiteKernel947 XuGap.NativePairProfileRead947
open XuGap.NativeGWMatrixProjection947 XuGap.NativeReflectedGrid947
open XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualU2QuaternionicBasis

/-- The fixed physical profile roster detects the actual four-dimensional
paired kernel, with the point-cap and geometric coverage explicitly
bound to the same occupied F. The cardinal loss uses the actual safe
torus-pair set and not an abstract full-support assumption. -/
theorem actual_rank4_safe_profile_roster (n r:ℕ) [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F)
    (hRank:Module.finrank ℂ (kernel n F)=4) (C h:ℝ)
    (hcap:∀ z∈kernel n F,‖z‖=1→∀ x:Grid n,‖(fieldHilbertEuc n).symm z x‖≤C*h^2)
    {I:Type*} [Fintype I] (f g:I→Grid n→ℝ)
    (hf:∀ i x,0≤f i x) (hg:∀ i x,0≤g i x)
    (hcover:∀ x y,XuGap.NativePairTorusCount947.safePair n r x y=true→
      1≤∑ i,f i x*g i y)
    (hloss:4*C^4*h^8*((n^4*((2*r)^4+4*(2*r+2)*n^3):ℕ):ℝ)≤1/2):
    ∃ u v:PiLp 2 (fun _:Grid n=>SC),
      GoodPairs (@nativeJ n _) (kernel n F)
        [(fieldHilbertEuc n u,-nativeJ (fieldHilbertEuc n u)),
         (fieldHilbertEuc n v,-nativeJ (fieldHilbertEuc n v))] ∧
      3/2≤∑ i,(profilePairRead u v (f i) (g i)).re:=by
  classical
  obtain ⟨u,v,hpairs,hsite,hmass⟩:=actual_pair_frame_mass_cap n F hF hRank C h hcap
  let safe:=XuGap.NativePairTorusCount947.safePair n r
  have hcap0:0≤4*C^4*h^8:=by positivity
  have hcount:((Finset.univ.filter (fun z:Grid n×Grid n=>safe z.1 z.2=false)).card:ℝ)≤
      ((n^4*((2*r)^4+4*(2*r+2)*n^3):ℕ):ℝ):=by
    exact_mod_cast XuGap.NativePairTorusCount947.badPair_card n r
  have hb:= (mul_le_mul_of_nonneg_left hcount hcap0).trans hloss
  have hs:=XuGap.NativePairSafeMass947.safe_mass_lower
    (actualSitePairKernel u v) safe 2 (4*C^4*h^8)
    (fun x y=>(hsite x y).2) hmass.ge
  have hsafe:3/2≤∑ x:Grid n,∑ y:Grid n,if safe x y then actualSitePairKernel u v x y else 0:=by
    linarith
  exact ⟨u,v,hpairs,profile_roster_lower u v f g hf hg safe (3/2) hcover hsafe⟩
end
end XuGap.NativeGWActualPairRoster947
#print axioms XuGap.NativeGWActualPairRoster947.actual_rank4_safe_profile_roster

import XuGap.NativePairComplexTrace947
import XuGap.NativePairRosterMass947
namespace XuGap.NativePairProfileRead947
noncomputable section
open scoped BigOperators Matrix
open XuGap.NativePairComplexTrace947 XuGap.NativeActualPairSiteKernel947
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeQColor

def profilePairRead {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC))
    (f g:Grid n→ℝ):ℂ:=
  halfTrace (weightedSiteGram u v (fun x=>(f x:ℂ)))*
    halfTrace (weightedSiteGram u v (fun x=>(g x:ℂ)))-
  halfTrace (weightedSiteGram u v (fun x=>(f x:ℂ))*weightedSiteGram u v (fun x=>(g x:ℂ)))

theorem profile_pair_read_eq {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC))
    (f g:Grid n→ℝ):
    profilePairRead u v f g=
      ((∑ x:Grid n,∑ y:Grid n,f x*g y*actualSitePairKernel u v x y:ℝ):ℂ):=by
  unfold profilePairRead
  rw [weighted_pair_complex]
  push_cast; rfl

theorem profile_pair_read_nonnegative {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC))
    (f g:Grid n→ℝ) (hf:∀x,0≤f x) (hg:∀x,0≤g x):
    0≤(profilePairRead u v f g).re:=by
  rw [profile_pair_read_eq,Complex.ofReal_re]
  exact Finset.sum_nonneg (fun x _=>Finset.sum_nonneg (fun y _=>
    mul_nonneg (mul_nonneg (hf x) (hg y)) (actualSitePair_nonnegative u v x y)))

/-- A finite fixed roster of real nonnegative physical profiles
whose products sum to at least one on the safe set. The actual
native k mass outside safe is supplied separately by point caps
and exact torus counting. -/
theorem profile_roster_lower {n:ℕ} [NeZero n] {I:Type*} [Fintype I]
    (u v:PiLp 2 (fun _:Grid n=>SC)) (f g:I→Grid n→ℝ)
    (hf:∀i x,0≤f i x) (hg:∀i x,0≤g i x)
    (safe:Grid n→Grid n→Bool) (c:ℝ)
    (hcover:∀ x y,safe x y=true→1≤∑ i,f i x*g i y)
    (hMass:c≤∑ x:Grid n,∑ y:Grid n,if safe x y then actualSitePairKernel u v x y else 0):
    c≤∑ i,(profilePairRead u v (f i) (g i)).re:=by
  simp_rw [profile_pair_read_eq,Complex.ofReal_re]
  exact XuGap.NativePairRosterMass947.roster_mass_lower (actualSitePairKernel u v) safe f g c
    (actualSitePair_nonnegative u v) hf hg hcover hMass

end
end XuGap.NativePairProfileRead947
#print axioms XuGap.NativePairProfileRead947.profile_pair_read_eq
#print axioms XuGap.NativePairProfileRead947.profile_pair_read_nonnegative
#print axioms XuGap.NativePairProfileRead947.profile_roster_lower

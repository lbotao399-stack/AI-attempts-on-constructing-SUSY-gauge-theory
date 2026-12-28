import XuGap.NativeReflectedDeck947
import XuGap.NativeReflectedPath947
import XuGap.NativePActualLift947
namespace XuGap.NativeActualDeckFrame947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativePActualLift947 XuGap.NativeReflectedP947
open XuGap.NativeReflectedBandVector947 XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947
open XuGap.NativeReflectedPath947 XuGap.NativeReflectedLiftConjugacy947
open XuGap.NativeSmoothBandRealDenom947

def gridVec (n:ℕ) (z:Alias):Vec:=fun i=>(z i:ℝ)/(n:ℝ)

theorem gridVec_shift (n:ℕ) [NeZero n] (z k:Alias):
    gridVec n (z+(n:ℤ) • k)=shiftVec k (gridVec n z):=by
  funext i
  change (((z i+(n:ℤ)*k i):ℤ):ℝ)/(n:ℝ)=z i/(n:ℝ)+k i
  push_cast
  have hn:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem gridVec_reflect (n:ℕ) (z:Alias):
    gridVec n (reflAlias z)=R (gridVec n z):=by
  funext i
  by_cases hi:i=2 <;> simp [gridVec,reflAlias,R,hi,neg_div]

theorem reduce_deck_shift (n:ℕ) (z k:Alias):
    reduce (n:=n) (z+(n:ℤ) • k)=reduce z:=by
  funext i
  simp [reduce,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]

theorem deck_shift (n:ℕ) [NeZero n] (z k:Alias):
    deck n (z+(n:ℤ) • k)=k+deck n z:=by
  funext i
  change (z i+(n:ℤ)*k i)/(n:ℤ)=k i+(z i)/(n:ℤ)
  rw [Int.mul_comm (n:ℤ),Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne n)]
  exact add_comm _ _

theorem gridVec_decomposition (n:ℕ) [NeZero n] (z:Alias):
    gridVec n z=shiftVec (deck n z) (gridVec n (representative (reduce (n:=n) z))):=by
  conv_lhs=>rw [lifted_decomposition n z,gridVec_shift]

/-- Actual native vertex frame on every lifted integer grid point.
Arbitrary SU2 representative frames are fixed once; all translates
are reconstructed by the exact original constant Γ and smooth Ω. -/
def actualDeckFrame (n:ℕ) (base:Vec→U) (z:Alias):U:=
  nativeFrame base (gridVec n (representative (reduce (n:=n) z))) (deck n z)

theorem actualDeckFrame_shift (n:ℕ) [NeZero n] (base:Vec→U) (z k:Alias):
    actualDeckFrame n base (z+(n:ℤ) • k)=
      gamma k*actualDeckFrame n base z*(Omega k (gridVec n z))⁻¹:=by
  unfold actualDeckFrame
  rw [reduce_deck_shift,deck_shift,nativeFrame_shift,←gridVec_decomposition]

def actualDeckFrameR (n:ℕ) (base:Vec→U) (z:Alias):U:=actualDeckFrame n base (reflAlias z)

theorem actualDeckFrameR_shift (n:ℕ) [NeZero n] (base:Vec→U) (z k:Alias):
    actualDeckFrameR n base (z+(n:ℤ) • k)=
      gamma k*actualDeckFrameR n base z*(OmegaR k (gridVec n z))⁻¹:=by
  have hs:reflAlias ((n:ℤ) • k)=(n:ℤ) • RK k:=by
    funext i
    by_cases hi:i=2 <;> simp [reflAlias,RK,hi]
  unfold actualDeckFrameR
  rw [reflAlias_add,hs,actualDeckFrame_shift,gamma_RK,gridVec_reflect]
  rfl

end
end XuGap.NativeActualDeckFrame947
#print axioms XuGap.NativeActualDeckFrame947.gridVec_shift
#print axioms XuGap.NativeActualDeckFrame947.gridVec_reflect
#print axioms XuGap.NativeActualDeckFrame947.reduce_deck_shift
#print axioms XuGap.NativeActualDeckFrame947.deck_shift
#print axioms XuGap.NativeActualDeckFrame947.gridVec_decomposition
#print axioms XuGap.NativeActualDeckFrame947.actualDeckFrame_shift
#print axioms XuGap.NativeActualDeckFrame947.actualDeckFrameR_shift

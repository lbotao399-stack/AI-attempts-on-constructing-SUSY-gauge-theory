import XuGap.NativeActualWordBackCancellation947
import XuGap.NativeActualWordTransportReflection947
namespace XuGap.NativeActualWordDeckPath947
noncomputable section
open XuGap.NativeDonorColorCocycle947 XuGap.NativeDonorColorReality947
open XuGap.NativeActualWordBackCancellation947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeReflectedDeck947 XuGap.NativeReflectedGrid947
open XuGap.NativeReflectedPeriodizedEdge947 XuGap.NativePTransitions947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeReflectedBandVector947
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths
open XuGap.ActualMagneticPathTransport

def liftedBackWord (n:ℕ) (eps:ℝ) (base:Vec→U):Alias→List Step→U
  | _,[]=>1
  | z,a::l=>backLift n eps base z a*liftedBackWord n eps base (z+stepVector a) l

def finiteDonorWord (n:ℕ) (eps:ℝ) (base:Vec→U):Grid n→List Step→Units NativeDonorColorCocycle947.COp
  | _,[]=>1
  | x,a::l=>donorAdHom (periodizedBackLink n (backLift n eps base) x a)*
      finiteDonorWord n eps base (torusShift n x (stepVector a)) l

theorem reduce_add_displacement (n:ℕ) (z r:Alias):
    reduce (n:=n) (z+r)=torusShift n (reduce z) r:=by
  funext i
  change (((z i+r i:ℤ):ZMod n))=(z i:ZMod n)+(r i:ZMod n)
  push_cast
  rfl

theorem deck_translate (n:ℕ) [NeZero n] (z k:Alias):
    deck n (z+(n:ℤ) • k)=deck n z+k:=by
  funext i
  change (z i+(n:ℤ)*k i)/(n:ℤ)=z i/(n:ℤ)+k i
  rw [mul_comm (n:ℤ) (k i),Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne n)]

theorem donorGamma_add_units (k l:Shift):
    donorAdHom (gamma k)*donorAdHom (gamma l)=donorAdHom (gamma (k+l)):=
  Units.ext (donorAd_gamma_add k l)

theorem donorGamma_zero_units:donorAdHom (gamma (0:Shift))=1:=by
  have h:gamma (0:Shift)=1:=by simp [gamma]
  rw [h,map_one]

/-- Exact lift of the entire physical donor-word path. Intermediate
deck matrices multiply in the same original adjoint representation;
central cocycle signs are removed by the proven donor adjoint, not
by silently dropping the original twisted boundary. -/
theorem finite_donor_lifted_path (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (z:Alias) (l:List Step):
    donorAdHom (gamma (deck n z))*finiteDonorWord n eps base (reduce z) l=
      donorAdHom (liftedBackWord n eps base z l)*
        donorAdHom (gamma (deck n (z+displacement stepVector l))):=by
  induction l generalizing z with
  | nil=>simp [finiteDonorWord,liftedBackWord,displacement]
  | cons a l ih=>
    let x:=reduce (n:=n) z
    let k:=deck n z
    let r:=stepVector a
    let m:=deck n (representative x+r)
    have hz:z=representative x+(n:ℤ) • k:=lifted_decomposition n z
    have hz':z+r=(representative x+r)+(n:ℤ) • k:=by rw [hz];abel
    have hd:deck n (z+r)=m+k:=by rw [hz',deck_translate]
    have ht:backLift n eps base z a=
        gamma k*backLift n eps base (representative x) a*(gamma k)⁻¹:=by
      nth_rw 1 [hz]
      rw [backLift_twist]
    have hstep:donorAdHom (gamma k)*donorAdHom (periodizedBackLink n (backLift n eps base) x a)=
        donorAdHom (backLift n eps base z a)*donorAdHom (gamma (deck n (z+r))):=by
      change donorAdHom (gamma k)*donorAdHom (backLift n eps base (representative x) a*gamma m)=_
      rw [ht,hd,map_mul,map_mul,map_mul,map_inv,←donorGamma_add_units]
      have hcomm:donorAdHom (gamma m)*donorAdHom (gamma k)=
          donorAdHom (gamma k)*donorAdHom (gamma m):=by
        rw [donorGamma_add_units,donorGamma_add_units,add_comm]
      rw [hcomm]
      group
    have he:=ih (z+r)
    rw [reduce_add_displacement] at he
    change donorAdHom (gamma k)*(donorAdHom (periodizedBackLink n (backLift n eps base) x a)*
      finiteDonorWord n eps base (torusShift n x r) l)=
      donorAdHom (backLift n eps base z a*liftedBackWord n eps base (z+r) l)*
        donorAdHom (gamma (deck n (z+(r+displacement stepVector l))))
    rw [←mul_assoc,hstep,mul_assoc,he,map_mul,←mul_assoc]
    rw [←add_assoc]
    
theorem finite_donor_closed_path (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (x:Grid n) (l:List Step) (hl:displacement stepVector l=0):
    finiteDonorWord n eps base x l=
      donorAdHom (liftedBackWord n eps base (representative x) l):=by
  have h:=finite_donor_lifted_path n eps base (representative x) l
  rw [reduce_representative,hl,add_zero,deck_representative_zero,donorGamma_zero_units,one_mul,mul_one] at h
  exact h

end
end XuGap.NativeActualWordDeckPath947
#print axioms XuGap.NativeActualWordDeckPath947.reduce_add_displacement
#print axioms XuGap.NativeActualWordDeckPath947.deck_translate
#print axioms XuGap.NativeActualWordDeckPath947.donorGamma_add_units
#print axioms XuGap.NativeActualWordDeckPath947.donorGamma_zero_units
#print axioms XuGap.NativeActualWordDeckPath947.finite_donor_lifted_path
#print axioms XuGap.NativeActualWordDeckPath947.finite_donor_closed_path

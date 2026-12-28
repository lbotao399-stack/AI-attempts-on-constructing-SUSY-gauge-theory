import XuGap.ActualNativeFlatTwist
import XuGap.ActualNativeOrderedTransport
namespace XuGap.ActualNativeTwistedPath
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeFlatTwist XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeFinitePath XuGap.ActualNativeOrderedTransport XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
variable {A:Type*} [NormedRing A] [NormedAlgebra ℂ A]

def twistedEdge (n:ℕ) (i:Fin 4) (ζ:ℂ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (a:Step):A:=
  twistFactor n i ζ x (stepVector a) • U x a

theorem twistedEdge_norm (n:ℕ) (i:Fin 4) (ζ:ℂ) (hζ:‖ζ‖=1)
    (U:ActualNativeTorusWeight.Site n→Step→A) (hU:∀ x a,‖U x a‖≤1)
    (x:ActualNativeTorusWeight.Site n) (a:Step):‖twistedEdge n i ζ U x a‖≤1:=by
  exact (norm_smul_le _ _).trans (by rw [twistFactor_norm n i ζ hζ,one_mul];exact hU x a)

theorem twisted_gridPath (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (l:List Step):
    gridPath n (twistedEdge n i ζ U) x l=twistFactor n i ζ x (displacement stepVector l) • gridPath n U x l:=by
  induction l generalizing x with
  | nil=>simp [gridPath,displacement,twistFactor_zero]
  | cons a l ih=>
      simp only [gridPath,twistedEdge,ih,displacement,List.map_cons,List.sum_cons,twistFactor_add n i ζ hζ]
      rw [smul_mul_smul_comm]

theorem twisted_gridPath_zero (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (l:List Step) (hl:displacement stepVector l=0):
    gridPath n (twistedEdge n i ζ U) x l=gridPath n U x l:=by
  rw [twisted_gridPath n i ζ hζ,hl,twistFactor_zero,one_smul]

theorem twistedEdge_cancel (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (U:ActualNativeTorusWeight.Site n→Step→A)
    (hU:∀ x a,U x a*U (torusShift n x (stepVector a)) (opposite a)=1)
    (x:ActualNativeTorusWeight.Site n) (a:Step):
    twistedEdge n i ζ U x a*twistedEdge n i ζ U (torusShift n x (stepVector a)) (opposite a)=1:=by
  unfold twistedEdge
  rw [smul_mul_smul_comm,hU,show stepVector (opposite a)= -stepVector a from
    eq_neg_of_add_eq_zero_left (by rw [add_comm];exact stepVector_opposite a),
    twistFactor_reverse n i ζ hζ,one_smul]

theorem twistedEdge_loop (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (U:ActualNativeTorusWeight.Site n→Step→A) (δ:ℝ)
    (hloop:∀ x a b,‖gridPath n U x [a,b,opposite a,opposite b]-1‖≤δ)
    (x:ActualNativeTorusWeight.Site n) (a b:Step):
    ‖gridPath n (twistedEdge n i ζ U) x [a,b,opposite a,opposite b]-1‖≤δ:=by
  rw [twisted_gridPath_zero n i ζ hζ]
  · exact hloop x a b
  · have ha:stepVector (opposite a)= -stepVector a:=eq_neg_of_add_eq_zero_left (by rw [add_comm];exact stepVector_opposite a)
    have hb:stepVector (opposite b)= -stepVector b:=eq_neg_of_add_eq_zero_left (by rw [add_comm];exact stepVector_opposite b)
    simp [displacement,ha,hb,add_assoc,add_left_comm,add_comm]

theorem twisted_orderTransport (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0)
    (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (r:Index):
    orderTransport n (twistedEdge n i ζ U) x r=twistFactor n i ζ x r • orderTransport n U x r:=by
  unfold orderTransport avgOrders
  simp_rw [twisted_gridPath n i ζ hζ,orderWord_displacement,←Finset.smul_sum]
  rw [smul_comm]

variable [StarRing A] [StarModule ℂ A]
theorem twistedEdge_star (n:ℕ) [NeZero n] (i:Fin 4) (ζ:ℂ) (hζ:ζ≠0) (hs:star ζ=ζ⁻¹)
    (U:ActualNativeTorusWeight.Site n→Step→A)
    (hstar:∀ x a,star (U x a)=U (torusShift n x (stepVector a)) (opposite a))
    (x:ActualNativeTorusWeight.Site n) (a:Step):
    star (twistedEdge n i ζ U x a)=twistedEdge n i ζ U (torusShift n x (stepVector a)) (opposite a):=by
  unfold twistedEdge
  rw [star_smul,hstar,twistFactor_star n i ζ hζ hs,
    show stepVector (opposite a)= -stepVector a from
      eq_neg_of_add_eq_zero_left (by rw [add_comm];exact stepVector_opposite a)]

end
end XuGap.ActualNativeTwistedPath
#print axioms XuGap.ActualNativeTwistedPath.twistedEdge_norm
#print axioms XuGap.ActualNativeTwistedPath.twisted_gridPath
#print axioms XuGap.ActualNativeTwistedPath.twisted_gridPath_zero
#print axioms XuGap.ActualNativeTwistedPath.twistedEdge_cancel
#print axioms XuGap.ActualNativeTwistedPath.twistedEdge_loop
#print axioms XuGap.ActualNativeTwistedPath.twisted_orderTransport
#print axioms XuGap.ActualNativeTwistedPath.twistedEdge_star

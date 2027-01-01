import ActualFreeRadialFFlux432
import ActualRadialLimitLite432

/-! Actual Wick pattern decomposition of an inserted conserved
S current. First F and then X choose two different exterior
mates; all remaining Wick factors have no current coordinate.
Each fixed mate pattern is conserved independently, even when
the two mates occupy different exterior points. -/
namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open scoped BigOperators Matrix
noncomputable section

def removeAt {α:Type*} (l:List α) (i:ℕ):List α := l.take i++l.drop (i+1)

/-- Exact two-current-letter recursion from the original wickRec.
The curvature letter is even and its mate cannot be the
odd same-slot spinor. Removing a curvature mate leaves the
spinor at the head and preserves the literal order of all
remaining fermion labels. -/
theorem wick_current_two_mates {k:ℕ} (x:Fin k→R4) (n:ℕ)
    (a b:Tagged k) (l:List (Tagged k))
    (ha:isOdd a.atom=false) (hb:isOdd b.atom=true) (hs:a.slot=b.slot) :
    wickRec x (n+2) (a::b::l)=
      ∑ i:Fin l.length,
        if a.slot≠(l.get i).slot ∧ isOdd a.atom=isOdd (l.get i).atom then
          pairKernel a.atom (l.get i).atom (x a.slot-x (l.get i).slot) *
           (∑ j:Fin (removeAt l i.val).length,
            let m := removeAt l i.val
            if b.slot≠(m.get j).slot ∧ isOdd b.atom=isOdd (m.get j).atom then
              pairSign b (m.take j.val)*
                pairKernel b.atom (m.get j).atom (x b.slot-x (m.get j).slot)*
                wickRec x n (removeAt m j.val)
            else 0)
        else 0 := by
  classical
  simp only [show n+2=n+1+1 by omega,wickRec,Fin.sum_univ_succ,
    List.length_cons,List.get_cons_zero,List.get_cons_succ,hs,ne_self, false_and,if_false,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · simp [ha,pairSign,List.take_succ_cons,List.drop_succ_cons,removeAt,wickRec]
  · rfl

/-- The exact divergence factorization is independently valid
for the curvature line and spinor line ending at DIFFERENT
physical exterior points. This is what justifies separate
radius independence of every contraction pattern. -/
theorem S_two_exterior_column_zero (xF xX:R4) (hF:xF≠0) (hX:xX≠0) (q:LowPlane) :
    Sfirst (curvDerivativeColumn xF q)*(fun a b=>spinorKernel a b xX)+
      Ssecond (curvColumn xF q) (fun μ a b=>spinorFirst xX μ a b)=0 := by
  apply literal_S_divergence
  · exact curvDerivative_maxwell xF hF q
  · exact curvDerivative_bianchi xF hF q
  · exact spinor_Dirac_row xX hX

/-- Local contraction degree of one actual fixed mate pattern.
The sum of the degrees is independent of all other Wick
contractions and of the chosen radius. -/
def localMateDegree (isLocalF isLocalX:Bool):ℕ :=
  (if isLocalF then 4 else 0)+(if isLocalX then 3 else 0)

theorem localMateDegree_cases :
    localMateDegree false false=0 ∧ localMateDegree false true=3 ∧
    localMateDegree true false=4 ∧ localMateDegree true true=7 := by
  norm_num [localMateDegree]

end
end ChargeCalibration

#print axioms ChargeCalibration.wick_current_two_mates
#print axioms ChargeCalibration.S_two_exterior_column_zero

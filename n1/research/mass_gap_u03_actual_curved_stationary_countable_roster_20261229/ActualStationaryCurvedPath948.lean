import XuGap.ActualStationaryPathForceJets948

/-! Actual marked path around an arbitrary background link register.
A negative edge differentiates exp(-t A) U^{-1} with the true shifted site.
No fake common commuting mark or flat approximation. -/
noncomputable section
namespace XuGap.ActualStationaryCurvedPath948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948
open NormedSpace

abbrev LinkBase := Site→Fin 4→Mat

def edgeJet (U V : LinkBase) (A:LinkLog) (k:ℕ) (t:ℝ) (x:Site) (s:Step) : Mat :=
  if s.2 then U x s.1 * (exp ℝ (t • A x s.1) * (A x s.1)^k)
  else (exp ℝ (t • (-A (x+stepVector s) s.1)) * (-A (x+stepVector s) s.1)^k) *
    V (x+stepVector s) s.1

theorem edgeJet_deriv (U V : LinkBase) (A:LinkLog) (k:ℕ) (t:ℝ) (x:Site) (s:Step) :
    HasDerivAt (fun z=>edgeJet U V A k z x s) (edgeJet U V A (k+1) t x s) t := by
  by_cases h:s.2
  · simp only [edgeJet,h,if_true]
    convert (hasDerivAt_const t (U x s.1)).mul (exp_pow_deriv (A x s.1) k t) using 1
    simp
  · simp only [edgeJet,h,if_false]
    convert (exp_pow_deriv (-A (x+stepVector s) s.1) k t).mul
      (hasDerivAt_const t (V (x+stepVector s) s.1)) using 1
    simp

theorem positive_negative_inverse (U V : LinkBase) (A:LinkLog)
    (h : ∀ x i,U x i*V x i=1) (t:ℝ) (x:Site) (i:Fin 4) :
    edgeJet U V A 0 t x (i,true)*
    edgeJet U V A 0 t (x+stepVector (i,true)) (i,false)=1 := by
  have he : x+stepVector (i,true)+stepVector (i,false)=x := by
    rw [add_assoc]
    exact congrArg (x+·) (stepVector_opposite (i,true)) |>.trans (add_zero _)
  simp only [edgeJet,if_true,if_false,Bool.false_eq_true,pow_zero,mul_one,he,smul_neg]
  rw [←mul_assoc, mul_assoc (U x i),←exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel,exp_zero,mul_one,h]

def pathJ0 (U V:LinkBase) (A:LinkLog) : Site→List Step→ℝ→Mat
  | _,[],_=>1
  | x,s::p,t=>edgeJet U V A 0 t x s * pathJ0 U V A (x+stepVector s) p t

def pathJ1 (U V:LinkBase) (A:LinkLog) : Site→List Step→ℝ→Mat
  | _,[],_=>0
  | x,s::p,t=>edgeJet U V A 1 t x s * pathJ0 U V A (x+stepVector s) p t+
      edgeJet U V A 0 t x s * pathJ1 U V A (x+stepVector s) p t

def pathJ2 (U V:LinkBase) (A:LinkLog) : Site→List Step→ℝ→Mat
  | _,[],_=>0
  | x,s::p,t=>edgeJet U V A 2 t x s * pathJ0 U V A (x+stepVector s) p t+
      2 • (edgeJet U V A 1 t x s * pathJ1 U V A (x+stepVector s) p t)+
      edgeJet U V A 0 t x s * pathJ2 U V A (x+stepVector s) p t

theorem literal_transport (U V:LinkBase) (A:LinkLog) (x:Site) (p:List Step) (t:ℝ) :
    pathJ0 U V A x p t = pathTransport stepVector (edgeJet U V A 0 t) x p := by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [pathJ0,pathTransport,ih]

theorem curved_first (U V:LinkBase) (A:LinkLog) (x:Site) (p:List Step) (t:ℝ) :
    HasDerivAt (pathJ0 U V A x p) (pathJ1 U V A x p t) t := by
  induction p generalizing x with
  | nil=>simpa [pathJ0,pathJ1] using hasDerivAt_const t (1:Mat)
  | cons s p ih=>exact (edgeJet_deriv U V A 0 t x s).mul (ih (x+stepVector s))

theorem curved_second (U V:LinkBase) (A:LinkLog) (x:Site) (p:List Step) (t:ℝ) :
    HasDerivAt (pathJ1 U V A x p) (pathJ2 U V A x p t) t := by
  induction p generalizing x with
  | nil=>simpa [pathJ1,pathJ2] using hasDerivAt_const t (0:Mat)
  | cons s p ih=>
    have e := (edgeJet_deriv U V A 1 t x s).mul (curved_first U V A (x+stepVector s) p t)
    have f := (edgeJet_deriv U V A 0 t x s).mul (ih (x+stepVector s))
    convert e.add f using 1; simp only [pathJ1,pathJ2,Nat.reduceAdd]
    abel

end XuGap.ActualStationaryCurvedPath948
end
#print axioms XuGap.ActualStationaryCurvedPath948.edgeJet_deriv
#print axioms XuGap.ActualStationaryCurvedPath948.positive_negative_inverse
#print axioms XuGap.ActualStationaryCurvedPath948.literal_transport
#print axioms XuGap.ActualStationaryCurvedPath948.curved_first
#print axioms XuGap.ActualStationaryCurvedPath948.curved_second

import PatchGap.Word

/-! The four occurrences give the exact derivative of the plaquette curvature in (10.15), in the supplied left direction. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

def loop (p : CurlRead n) : List (Link n × Bool) :=
  [((p.1,p.2.1),true), ((advance p.1 p.2.1,p.2.2),true),
   ((advance p.1 p.2.2,p.2.1),false), ((p.1,p.2.2),false)]

theorem word_square (V : Config n) (p : CurlRead n) :
    word V (loop p) = plaquette V p.1 p.2.1 p.2.2 := by
  simp only [loop,word,value,plaquette,mul_assoc,mul_one,ite_true,Bool.false_eq_true,ite_false]

def curvature (V : Config n) (p : CurlRead n) (c : Fin 3) :=
  coord c (plaquette V p.1 p.2.1 p.2.2)

def dCurv (V : Config n) (p : CurlRead n) (c : Fin 3) (z : Coordinate n) :=
  coord c (linear V z (loop p))

theorem curvature_deriv (V : Config n) (p : CurlRead n) (c : Fin 3) (z : Coordinate n) :
    HasDerivAt (fun s => curvature (vary V z s) p c) (dCurv V p c z) 0 := by
  have h := word_deriv V z (loop p)
  simp only [word_square] at h
  exact (coord c).hasFDerivAt.comp_hasDerivAt _ h

theorem dCurv_zero (V : Config n) (p : CurlRead n) (c : Fin 3) (z : Coordinate n)
    (h : z.1 ∉ possible (loop p)) : dCurv V p c z = 0 := by
  rw [dCurv,word_zero _ _ _ h,map_zero]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.loop
#print axioms XuGap.PatchGap.word_square
#print axioms XuGap.PatchGap.curvature
#print axioms XuGap.PatchGap.dCurv
#print axioms XuGap.PatchGap.curvature_deriv
#print axioms XuGap.PatchGap.dCurv_zero

import CovariantEdge

/-!
# Covariant derivatives at the winding of the finite grid
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

def twistRead (k : Shift) (x : Vec) : SU2 :=
  special (rotation k x) (Omega_SU _ _)

def edgeRead (ε t : ℝ) (x : Vec) (i : Fin 4) : SU2 :=
  special (edge ε t x i) (edge_SU _ _ _ _)

theorem link_inj : Function.Injective unitaryLink := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg Units.val h

theorem rotation_step (ε t : ℝ) (x : Vec) (i j : Fin 4) :
    edgeRead ε t (x+e j) i * twistRead (axisWinding j) (x+t • e i) =
      twistRead (axisWinding j) x * edgeRead ε t x i := by
  apply link_inj
  rw [unitary_product,unitary_product]
  simp only [edgeRead,twistRead,special_unit,edge_seam]
  change _ * (rotation (axisWinding j) (x+t • e i))⁻¹ * rotation (axisWinding j) (x+t • e i) = _
  rw [inv_mul_cancel_right]
  rfl

def periodicColor (v : Vec → Fiber) : Prop :=
  ∀ (x : Vec) (i : Fin 4), v (x+e i) = fiberAct (twistRead (axisWinding i) x) (v x)

theorem parallel_seam (ε t : ℝ) {v : Vec → Fiber} (p : periodicColor v)
    (x : Vec) (i j : Fin 4) :
    parallel ε v i (x+e j,t) = fiberAct (twistRead (axisWinding j) x) (parallel ε v i (x,t)) := by
  rw [parallel_actual,parallel_actual,add_right_comm x (e j),p,←fiber_mul,←fiber_mul]
  exact congrArg (fun u => fiberAct u (v (x+t • e i))) (rotation_step ε t x i j)

theorem covariant_seam (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v)
    (p : periodicColor v) (i : Fin 4) : periodicColor (covariant ε v i) := by
  intro x j
  let L := (fiberAct (twistRead (axisWinding j) x)).toContinuousLinearMap.restrictScalars ℝ
  have d := L.hasFDerivAt.comp_hasDerivAt 0 (parallel_derivative ε h i x)
  have q := parallel_derivative ε h i (x+e j)
  rw [show (fun t => parallel ε v i (x+e j,t)) =
      L ∘ (fun t => parallel ε v i (x,t)) from funext fun t => parallel_seam ε t p x i j] at q
  exact q.unique d

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem winding_color {v : Vec → Fiber} (p : periodicColor v) (x : Vec) (y : Site n)
    (j : Fin 4) :
    v (shiftVec (wind y j) x) = fiberAct (twistRead (wind y j) x) (v x) := by
  rw [wind]
  split_ifs
  · have q : shiftVec (axisWinding j) x = x+e j := by
      funext l
      simp [axisWinding,shiftVec,e,Pi.single_apply]
    rw [show (Pi.single j 1 : Shift) = axisWinding j from rfl,q]
    exact p x j
  · have a : twistRead 0 x = 1 := by
      apply link_inj
      rw [twistRead,special_unit]
      have b : rotation 0 x = 1 := by simp [rotation,Omega,theta,winding,diagonalU_zero]
      rw [b]
      exact Units.ext rfl
    have d : shiftVec 0 x = x := by ext l; simp [shiftVec]
    rw [a,d,fiber_one]

theorem seam_forward (ε : ℝ) (x : Site n) (i : Fin 4) :
    seam (reference ε n) (x,i) =
      edgeRead ε (n:ℝ)⁻¹ (vertex x) i * twistRead (wind x i) (vertex (advance x i)) := by
  apply link_inj
  rw [forward_link,unitary_product,edgeRead,twistRead,special_unit,special_unit]

theorem vertex_read (ε : ℝ) {v : Vec → Fiber} (p : periodicColor v)
    (x : Site n) (i : Fin 4) :
    fiberAct (seam (reference ε n) (x,i)) (v (vertex (advance x i))) =
      parallel ε v i (vertex x,(n:ℝ)⁻¹) := by
  rw [seam_forward,fiber_mul,←winding_color p,vertex_next,parallel_actual]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.link_inj
#print axioms XuGap.MagneticGrid.rotation_step
#print axioms XuGap.MagneticGrid.parallel_seam
#print axioms XuGap.MagneticGrid.covariant_seam
#print axioms XuGap.MagneticGrid.winding_color
#print axioms XuGap.MagneticGrid.seam_forward
#print axioms XuGap.MagneticGrid.vertex_read

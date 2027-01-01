import ActualPaperSmoothFixedCutoffLight432
import YM.CF.Cubes.Refine
import Mathlib.Topology.Order.Compact
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.SU YM.CF.Lat YM.Lattice Matrix
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
open scoped Matrix.Norms.Frobenius in
/-- Native SU2 chord zero exactly at the group identity. The chord uses
its original normalized Frobenius norm, not a redefined operator norm. -/
theorem actualPaperNativeChordZero432(u:E)(h:SU.group.chord u=0):u=1:=by
  unfold Gauge.chord at h
  have hn : Real.sqrt (SU.group.repDim:ℝ)≠0:=by positivity
  have hm : SU.group.mat u-1=0:=norm_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hn)
  apply SU.group.mat_injective
  simpa using sub_eq_zero.mp hm
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
/-- Uniform fixed radius ensuring both actual fundamental and adjoint
representation admissibility. Compactness/continuity are on the same
native group, independent of lattice size and any RG period. -/
theorem actualPaperGuardGroupRadius432(e:ℝ)(he:0<e):
  ∃r:ℝ,0<r∧r≤1/1000∧∀u:E,SU.group.chord u<r→
      ‖(firstF u).val-1‖<e ∧ ‖(matter u).val-1‖<e:=by
  let f:E→ℝ:=fun u=>max ‖(firstF u).val-1‖ ‖(matter u).val-1‖
  have hf:Continuous f:=by
    unfold f
    change Continuous (fun u:E=>max ‖fund u-1‖ ‖(matter u).val-1‖)
    exact ((fund_cont.sub continuous_const).norm).max ((matter_cont.sub continuous_const).norm)
  let S:Set E:={u|e≤f u}
  have hs:IsCompact S:= (isClosed_le continuous_const hf).isCompact
  have h1:f 1=0:=by
    unfold f
    rw [map_one firstF,map_one matter]
    simp
  by_cases hS:S.Nonempty
  · obtain ⟨u,hu,hmin⟩:=hs.exists_isMinOn hS SU.group.continuous_chord.continuousOn
    have hch:0<SU.group.chord u:=by
      have hn:=SU.group.chord_nonneg u
      by_contra! h
      have hEq:SU.group.chord u=0:=le_antisymm h hn
      have hv:=actualPaperNativeChordZero432 u hEq
      subst u
      change e≤f 1 at hu
      rw [h1] at hu
      exact (not_le_of_gt he) hu
    refine ⟨min (SU.group.chord u) (1/1000),lt_min hch (by norm_num),min_le_right _ _,?_⟩
    intro v hv
    have hn:v∉S:=fun hh=>not_lt_of_ge (hmin hh) (hv.trans_le (min_le_left _ _))
    have he':f v<e:=lt_of_not_ge hn
    exact ⟨(le_max_left _ _).trans_lt he',(le_max_right _ _).trans_lt he'⟩
  · refine ⟨1/1000,by norm_num,le_rfl,fun v _=>?_⟩
    have he':f v<e:=lt_of_not_ge (fun hv=>hS ⟨v,hv⟩)
    exact ⟨(le_max_left _ _).trans_lt he',(le_max_right _ _).trans_lt he'⟩
/-- Reverse oriented plaquette is the inverse of the same closed elementary
square, including the actual stored link positions. -/
theorem actualPaperSquareReverse432{N:Side}(U:Bkg N)(x:Site N)(i j:Axis):
    travel U x (square j i)=(travel U x (square i j))⁻¹:=by
  simp only [square,travel,Step.pos_read,Step.neg_read,Step.vec_pos,Step.vec_neg]
  rw [show x+step i+step j-step i=x+step j by abel,
      show x+step j+step i-step j=x+step i by abel,
      show x+step i+step j+-step i-step j=x by abel,
      show x+step j+step i+-step j-step i=x by abel]
  simp [_root_.mul_inv_rev,mul_assoc]
/-- Every positively oriented native face small enough implies literal
physical Cube.Guard simultaneously in the defining and matter reps. -/
theorem actualPaperNativeGuardRadius432(e:ℝ)(he:0<e):
    ∃r:ℝ,0<r∧r≤1/1000∧∀ (N:Side)(U:Bkg N),
      (∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e:=by
  obtain ⟨r,hr,hcap,h⟩:=actualPaperGuardGroupRadius432 e he
  refine ⟨r,hr,hcap,fun N U hU=>?_⟩
  have hP(x:Site N)(i j:Axis)(hij:i≠j):SU.group.chord (travel U x (square i j))<r:=by
    rcases lt_or_gt_of_ne hij with h1|h2
    · exact hU (x,⟨(i,j),h1⟩)
    · rw [actualPaperSquareReverse432 U x j i,SU.group.chord_inv]
      exact hU (x,⟨(j,i),h2⟩)
  exact ⟨fun x i j hij=>(h _ (hP x i j hij)).1.le,fun x i j hij=>(h _ (hP x i j hij)).2.le⟩
end
end Paper
#print axioms Paper.actualPaperNativeChordZero432
#print axioms Paper.actualPaperGuardGroupRadius432
#print axioms Paper.actualPaperSquareReverse432
#print axioms Paper.actualPaperNativeGuardRadius432

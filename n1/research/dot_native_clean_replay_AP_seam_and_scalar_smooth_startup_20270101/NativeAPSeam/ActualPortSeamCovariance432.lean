import ActualPortSeamSign432
import ActualPortColorBasisOverlap432
import YM.CF.Mir.Spin

/-! Exact AP cut relocation on the same raw gauge links. The
phase is a real site sign, not a gauge-weight modification.
Unmarked Berezin Jacobian is one (four spin components). -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] opCStarAlgebra
set_option maxHeartbeats 800000
variable {N:Side}{K n:Type*}[Group K][Fintype n][DecidableEq n][Nonempty n]

theorem actualPortSeamSignReal432 (d x:Site N):
    star (actualPortSeamSiteSign432 d x)=actualPortSeamSiteSign432 d x := by
  unfold actualPortSeamSiteSign432 actualPortSeamSignOne432
  simp_rw [star_prod]
  apply Finset.prod_congr rfl
  intro i hi
  split <;> simp

def actualPortSeamUnitary432 (N:Side)(n:Type*)[Fintype n][DecidableEq n]
    (d:Site N):UNI (Tx N n) :=
  ⟨jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×n))),
    jump_unitary _ _ (fun x=>by
      constructor <;> simp only [star_smul,star_one,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
        smul_smul,one_mul,actualPortSeamSignReal432,actualPortSeamSiteSignSquare432,one_smul])⟩

theorem actualPortSeamShift432 (d:Site N)(R:K→* UNI n)(U:RLink N K)(i:Axis):
    twist (actualPortSeamUnitary432 N n d) (shift R U (anticut N) i)=
      shift R U d i := by
  rw [twist_formula]
  unfold actualPortSeamUnitary432 shift
  dsimp only
  rw [jump_star,jump_mul,jump_mul]
  simp only [Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply]
  congr 1
  funext x
  unfold hop
  simp only [star_smul,star_one,actualPortSeamSignReal432,Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc,smul_smul,one_mul,mul_one]
  have he:=actualPortSeamSiteStep432 d x i
  have hs: seam (anticut N) x i * seam (anticut N) x i=1 := by
    unfold seam;split <;> norm_num
  have hc:actualPortSeamSiteSign432 d x * seam (anticut N) x i *
      actualPortSeamSiteSign432 d (advance i x)=seam d x i:=by
    calc _=(actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d (advance i x))*seam (anticut N) x i:=by ring
      _=_:=by rw [he,mul_right_comm,hs,one_mul]
  -- The remaining scalar may be in the opposite multiplication order.
  rw [show actualPortSeamSiteSign432 d (advance i x) *
    (seam (anticut N) x i * actualPortSeamSiteSign432 d x)=seam d x i by
      rw [←hc];ring]

theorem actualPortSeamSpin432 (d:Site N)(A:Op SpinIdx):
    twist (actualPortSeamUnitary432 N n d) (spin N n A)=spin N n A := by
  rw [twist_formula]
  unfold actualPortSeamUnitary432 spin
  dsimp only
  rw [jump_star,jump_mul,jump_mul]
  simp only [Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply]
  congr 1
  funext x
  simp only [star_smul,star_one,actualPortSeamSignReal432,Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc,smul_smul,one_mul,mul_one,actualPortSeamSiteSignSquare432,one_smul]

theorem actualPortSeamWilson432 (d:Site N)(R:K→* UNI n)(U:RLink N K):
    twist (actualPortSeamUnitary432 N n d) (frame R U (anticut N)).H0=(frame R U d).H0 := by
  unfold WilsonFrame.H0 WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
  simp only [map_add,map_neg,map_one,map_sum,map_sub,map_smul,map_star,map_mul]
  change -1 + ∑ i, (1 - (1/2:ℝ) •
    (twist (actualPortSeamUnitary432 N n d) (shift R U (anticut N) i) +
    star (twist (actualPortSeamUnitary432 N n d) (shift R U (anticut N) i))) +
    twist (actualPortSeamUnitary432 N n d) (spin N n (gammaOp i)) *
    ((1/2:ℝ) • (twist (actualPortSeamUnitary432 N n d) (shift R U (anticut N) i) -
    star (twist (actualPortSeamUnitary432 N n d) (shift R U (anticut N) i))))) = _
  simp only [actualPortSeamShift432,actualPortSeamSpin432]
  rfl

theorem actualPortSeamHermitian432 (d:Site N)(R:K→* UNI n)(U:RLink N K):
    twist (actualPortSeamUnitary432 N n d) (frame R U (anticut N)).H=(frame R U d).H := by
  unfold WilsonFrame.H
  rw [map_mul,actualPortSeamWilson432]
  change twist (actualPortSeamUnitary432 N n d) (spin N n grading)*_ =_
  rw [actualPortSeamSpin432]
  rfl

theorem actualPortSeamOverlap432 (d:Site N)(R:K→* UNI n)(U:RLink N K)
    (h:Safe (frame R U (anticut N)).H):
    twist (actualPortSeamUnitary432 N n d) (frame R U (anticut N)).overlap=(frame R U d).overlap := by
  unfold WilsonFrame.overlap
  simp only [map_smul,map_add,map_one,map_mul]
  rw [actualPortColorChangePolar432 _ _ h,actualPortSeamHermitian432]
  change (1/2:ℝ) • (1+twist (actualPortSeamUnitary432 N n d) (spin N n grading)*_) =_
  rw [actualPortSeamSpin432]
  rfl
end
end Paper
#print axioms Paper.actualPortSeamShift432
#print axioms Paper.actualPortSeamOverlap432

import SpinRead
import XuGap.ActualNativeBandInvolution
import XuGap.ActualStationaryReflectedBandWidth948

/-! LITERAL native physical chart is reflected, unlike the
orientation-preserving auxiliary Clifford intertwiner. SpinRead
flips one gamma and the grading, neutralSite flips the same spatial
axis. The native negative band becomes physical positive band. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedSpinSign948
open scoped BigOperators Matrix
open Matrix
open XuGap.MagneticGrid
open XuGap.MagneticSpin947 XuGap.ActualNativeBandInvolution
open XuGap.NativeSmoothBandSpin947 XuGap.NativeActualSmoothBand947
open XuGap.ActualStationaryReflectedBandWidth948
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin gradingSpin)

def S:Spin→ₗ[ℂ](Fin 4→ℂ) where
  toFun:=toPhysical
  map_add' v w:=by
    funext i
    fin_cases i <;> simp [toPhysical,mul_add,add_comm]
  map_smul' c v:=by
    funext i
    fin_cases i <;> simp [toPhysical,mul_comm,←mul_assoc]

def physicalSlash (r:Fin 4→ℝ) (w:Fin 4→ℂ):Fin 4→ℂ:=
  ∑ i,(r i:ℂ) • (gammaSpin i).mulVec w

theorem reflected_grading_S (v:Spin):
    S (gamma5 v)= -(gradingSpin.mulVec (S v)) := by
  change toPhysical (gamma5 v)=_
  rw [gamma5_apply]
  exact (neg_eq_iff_eq_neg.mp (physical_grading v).symm)

theorem reflected_slash_S (r:Fin 4→ℝ) (v:Spin):
    S (realSlash r v)=physicalSlash (turnP r) (S v) := by
  rw [realSlash_apply,map_sum]
  unfold physicalSlash
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  have he:=reflected_gamma i v
  change (gammaSpin i).mulVec (S v)=(if i=2 then -S (gamma i v) else S (gamma i v)) at he
  by_cases hi:i=2 <;> simp [turnP,hi] at he ⊢
  · simp [he]
  · rw [he]

theorem graphEnergy_turn (r:Fin 4→ℝ):graphEnergy (turnP r)=graphEnergy r:=by
  unfold graphEnergy realGraphSize
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:i=2 <;> simp [turnP,hi]

def physicalSignGraph (r:Fin 4→ℝ) (w:Fin 4→ℂ):Fin 4→ℂ :=
  ((2*graphEnergy r-1:ℝ):ℂ) • gradingSpin.mulVec w+
  (2*Complex.I*(graphEnergy r:ℂ)) • gradingSpin.mulVec (physicalSlash r w)

theorem reflected_signGraph (r:Fin 4→ℝ) (v:Spin):
    S (signGraph r v) = -(physicalSignGraph (turnP r) (S v)) := by
  unfold signGraph physicalSignGraph
  change S (((2*graphEnergy r-1:ℝ):ℂ) • gamma5 v+
    (2*Complex.I*(graphEnergy r:ℂ)) • gamma5 (realSlash r v))=_
  rw [map_add,map_smul,map_smul,reflected_grading_S,reflected_grading_S,reflected_slash_S,graphEnergy_turn]
  simp [smul_neg,neg_add,add_comm]

def physicalBandSign (k:ℕ) (p:Fin 4→ℝ) (w:Fin 4→ℂ):Fin 4→ℂ :=
  if p=0 then -(gradingSpin.mulVec w) else physicalSignGraph (smoothBandWidth k p) w

theorem reflected_literal_band (k:ℕ) (p:Fin 4→ℝ) (v:Spin):
    S (realBandSign k p v)= -(physicalBandSign k (turnP p) (S v)) := by
  by_cases h:p=0
  · subst p
    have ht:turnP (0:Fin 4→ℝ)=0:=by funext i;by_cases hi:i=2 <;> simp [turnP,hi]
    rw [realBandSign_zero]
    change S (-gamma5 v)=_
    rw [map_neg,reflected_grading_S,ht]
    simp [physicalBandSign]
  · have ht:turnP p≠0:=by
      intro h0
      have h1:=congrArg turnP h0
      rw [turnP_twice] at h1
      apply h
      rw [h1]
      funext i
      by_cases hi:i=2 <;> simp [turnP,hi]
    rw [realBandSign_nonzero k p h,reflected_signGraph,physicalBandSign,if_neg ht,actual_width_turn]

theorem reflected_occupied_positive (k:ℕ) (p:Fin 4→ℝ) (v:Spin):
    S ((1/2:ℂ) • (v-realBandSign k p v))=
      (1/2:ℂ) • (S v+physicalBandSign k (turnP p) (S v)) := by
  rw [map_smul,map_sub,reflected_literal_band,sub_neg_eq_add]

end XuGap.ActualStationaryReflectedSpinSign948
end
#print axioms XuGap.ActualStationaryReflectedSpinSign948.reflected_grading_S
#print axioms XuGap.ActualStationaryReflectedSpinSign948.reflected_slash_S
#print axioms XuGap.ActualStationaryReflectedSpinSign948.graphEnergy_turn
#print axioms XuGap.ActualStationaryReflectedSpinSign948.reflected_signGraph
#print axioms XuGap.ActualStationaryReflectedSpinSign948.reflected_literal_band
#print axioms XuGap.ActualStationaryReflectedSpinSign948.reflected_occupied_positive

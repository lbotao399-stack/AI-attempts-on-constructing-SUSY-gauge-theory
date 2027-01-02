import ActualOldFrameExpGroupCore432
import OriginalActualRepairCompactAngle851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ActualOldNativeDirectAPWeakSlackCap432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section
theorem actualOldCompactAngleLeChord432(u:SU2):
    angle u≤(Real.pi/2)*chord u:=by
  have hθ0:0≤angle u:=Real.arccos_nonneg _
  have hθπ:angle u≤Real.pi:=Real.arccos_le_pi _
  have hs0:0≤Real.sin (angle u/2):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:chord u=2*Real.sin (angle u/2):=by
    have hch:=chord_sq u
    rw [←nativeAngleCos u] at hch
    have hh:=Real.cos_two_mul (angle u/2)
    rw [show 2*(angle u/2)=angle u by ring] at hh
    have hc0:0≤chord u:=Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hc0 (by positivity : 0≤2*Real.sin (angle u/2))).mp
    nlinarith [Real.sin_sq_add_cos_sq (angle u/2)]
  have hc:=Real.mul_le_sin (x:=angle u/2) (by linarith) (by linarith)
  have hcp:=mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  have he:Real.pi*(2/Real.pi*(angle u/2))=angle u:=by field_simp
  rw [he] at hcp
  rw [hs]
  linarith

def actualOldCompactLogVector432(u:SU2):Fin 3→ℝ:=
  fun c=>(angle u/Real.sin (angle u))*
    (![ (fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im ]:Fin 3→ℝ) c

theorem actualOldCompactQuaternionForm432(u:SU2):
    fundamental u=quat (fundamental u 0 0).re (fundamental u 0 0).im
      (fundamental u 0 1).re (fundamental u 0 1).im:=by
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  change fundamental u=quat z.re z.im w.re w.im
  have hu:fundamental u=!![z,w;-star w,star z]:=fundamental_form u
  rw [hu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
      simp [quat,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem actualOldCompactLogVectorSq432(u:SU2)(hu:chord u<2):
    ∑c:Fin 3,actualOldCompactLogVector432 u c^2=(angle u)^2:=by
  let θ:=angle u
  have hθ0:0≤θ:=Real.arccos_nonneg _
  have hθπ:θ<Real.pi:=angleLtPi u hu
  have hphys:=physicalUnitNorm u
  rw [←nativeAngleCos u] at hphys
  have hsin:Real.sin θ^2=(fundamental u 0 0).im^2+
      (fundamental u 0 1).re^2+(fundamental u 0 1).im^2:=by
    dsimp [θ]
    nlinarith [Real.sin_sq_add_cos_sq (angle u)]
  unfold actualOldCompactLogVector432
  change ∑c:Fin 3,((θ/Real.sin θ)*
    (![ (fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im ]:Fin 3→ℝ) c)^2=θ^2
  by_cases hθ:θ=0
  · simp [hθ]
  · have hsn:(Real.sin θ)≠0:=(Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθ)) hθπ).ne'
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    calc
      _=(θ/Real.sin θ)^2*((fundamental u 0 0).im^2+
          (fundamental u 0 1).re^2+(fundamental u 0 1).im^2):=by ring
      _=(θ/Real.sin θ)^2*Real.sin θ^2:=by rw [hsin]
      _=θ^2:=by field_simp

theorem actualOldCompactLogExp432(u:SU2)(hu:chord u<2):
    actualFrameExpGroup (actualOldCompactLogVector432 u)=u:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (actualOldCompactLogVector432 u))=fundamental u
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,actualOldCompactLogVectorSq432 u hu]
  let θ:=angle u
  have hθ0:0≤θ:=Real.arccos_nonneg _
  have hθπ:θ<Real.pi:=angleLtPi u hu
  by_cases hθ:θ=0
  · have hcos: (fundamental u 0 0).re=1:=by
      rw [←nativeAngleCos u]
      change Real.cos θ=1;rw [hθ,Real.cos_zero]
    have hh:=physicalUnitNorm u
    have hvi:(fundamental u 0 0).im=0:=by nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
    have hvr:(fundamental u 0 1).re=0:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).im]
    have hva:(fundamental u 0 1).im=0:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re]
    change quat (actualFrameCosSeries (θ^2)) _ _ _=fundamental u
    rw [hθ]
    rw [actualOldCompactQuaternionForm432 u,hcos,hvi,hvr,hva]
    have hzero:actualFrameCosSeries 0=1:=by simpa using actualFrameCosSquareEval 0
    simp [actualOldCompactLogVector432,show angle u=0 from hθ,hzero]
  · have hs0:Real.sin θ≠0:=(Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθ)) hθπ).ne'
    rw [actualFrameCosSquareEval,actualFrameSincSquareEval _ hθ]
    have he: (Real.sin θ/θ)*(θ/Real.sin θ)=1:=by field_simp
    rw [actualOldCompactQuaternionForm432 u,←nativeAngleCos u]
    simp only [actualOldCompactLogVector432,←mul_assoc]
    change quat (Real.cos θ)
      ((Real.sin θ/θ)*(θ/Real.sin θ)*_) ((Real.sin θ/θ)*(θ/Real.sin θ)*_) ((Real.sin θ/θ)*(θ/Real.sin θ)*_)=_
    rw [he]
    simp [θ]

theorem actualOldCompactLogCoordLeAngle432(u:SU2)(hu:chord u<2)(c:Fin 3):
    |actualOldCompactLogVector432 u c|≤angle u:=by
  have hh:=actualOldCompactLogVectorSq432 u hu
  have hc:(actualOldCompactLogVector432 u c)^2≤
      ∑d:Fin 3,(actualOldCompactLogVector432 u d)^2:=
    Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ c)
  rw [hh,←sq_abs] at hc
  exact (sq_le_sq₀ (abs_nonneg _) (Real.arccos_nonneg _)).mp hc

end
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldNativeLocalPhysicalLog432(U:Config n)(S:Finset (Link n)):Link n×Fin 3→ℝ:=
  fun q=>if q.1∈S then actualOldCompactLogVector432 (U q.1) q.2 else 0
theorem actualOldNativeLocalPhysicalLogRead432(U:Config n)(S:Finset (Link n))(δ:ℝ)
    (hδ:δ<2)(h:∀e∈S,chord (U e)≤δ):
    ∀e∈S,actualFrameExpGroup (fun c=>actualOldNativeLocalPhysicalLog432 U S (e,c))=U e:=by
  intro e he
  have hh:chord (U e)<2:=(h e he).trans_lt hδ
  have hE:(fun c=>actualOldNativeLocalPhysicalLog432 U S (e,c))=actualOldCompactLogVector432 (U e):=by
    funext c;simp [actualOldNativeLocalPhysicalLog432,he]
  rw [hE,actualOldCompactLogExp432 (U e) hh]
theorem actualOldNativeLocalPhysicalLogNorm432(U:Config n)(S:Finset (Link n))(δ:ℝ)
    (hδ0:0≤δ)(hδ:δ<2)(h:∀e∈S,chord (U e)≤δ):
    ‖actualOldNativeLocalPhysicalLog432 U S‖≤(Real.pi/2)*δ:=by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hδ0)).mpr
  intro q
  by_cases he:q.1∈S
  · simp only [actualOldNativeLocalPhysicalLog432,if_pos he,Real.norm_eq_abs]
    exact (actualOldCompactLogCoordLeAngle432 (U q.1) ((h q.1 he).trans_lt hδ) q.2).trans
      ((actualOldCompactAngleLeChord432 (U q.1)).trans (mul_le_mul_of_nonneg_left (h q.1 he) (by positivity)))
  · simp only [actualOldNativeLocalPhysicalLog432,if_neg he,norm_zero]
    positivity
end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogExp432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPhysicalLogRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPhysicalLogNorm432

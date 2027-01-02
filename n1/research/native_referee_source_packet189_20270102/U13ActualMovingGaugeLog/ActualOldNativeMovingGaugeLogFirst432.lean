import Step05ActualNativeQuaternionDerivative432
import Step05ActualNativeRawJointNoiseFlatSmooth432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
noncomputable section
theorem actualOldNativeMovingGaugeLogFirst432 (f u g:ℝ→SU2)(hf0:f 0=1)(hu0:u 0=1)(hg0:g 0=1)
 (hf:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (f t) i j) 0)
 (hu:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (u t) i j) 0)
 (hg:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (g t) i j) 0):
 deriv (fun t=>actualOldCompactLogVector432 (f t*u t*(g t)⁻¹)) 0 =
   deriv (fun t=>actualOldCompactLogVector432 (u t)) 0+
   deriv (fun t=>actualOldCompactLogVector432 (f t)) 0-
   deriv (fun t=>actualOldCompactLogVector432 (g t)) 0 :=by
 let gi:=fun t:ℝ=>(g t)⁻¹
 have hgi0:gi 0=1:=by simp [gi,hg0]
 have hgi:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (gi t) i j) 0:=fun i j=>rawTopGroupInverseEntrySmoothAt432 0 g hg i j
 have hprod:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (f t*u t) i j) 0:=fun i j=>rawTopGroupProductEntrySmoothAt432 0 f u hf hu i j
 have hprod0:(fun t:ℝ=>f t*u t) 0=1:=by simp [hf0,hu0]
 have hfull:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (f t*u t*gi t) i j) 0:=fun i j=>rawTopGroupProductEntrySmoothAt432 0 (fun t=>f t*u t) gi hprod hgi i j
 have hfull0:(fun t:ℝ=>f t*u t*gi t) 0=1:=by simp [hf0,hu0,hgi0]
 have hinv:=actualOldQuaternionReadDerivativeProd432 g gi hg0 hgi0 hg hgi
 have he:(fun t:ℝ=>actualOldQuaternionRead432 (g t*gi t))=fun _=>actualOldQuaternionRead432 (1:SU2):=by funext t;simp [gi]
 rw [he,deriv_const] at hinv
 have hgiD:deriv (fun t=>actualOldQuaternionRead432 (gi t)) 0= -deriv (fun t=>actualOldQuaternionRead432 (g t)) 0:=by
   calc
    _=(deriv (fun t=>actualOldQuaternionRead432 (g t)) 0+deriv (fun t=>actualOldQuaternionRead432 (gi t)) 0)-deriv (fun t=>actualOldQuaternionRead432 (g t)) 0:=by abel
    _=_:=by rw [←hinv,zero_sub]
 change deriv (fun t=>actualOldCompactLogVector432 (f t*u t*gi t)) 0=_
 rw [actualOldCompactLogReadDerivative432 _ hfull0 hfull,actualOldCompactLogReadDerivative432 u hu0 hu,actualOldCompactLogReadDerivative432 f hf0 hf,actualOldCompactLogReadDerivative432 g hg0 hg,
   actualOldQuaternionReadDerivativeProd432 (fun t=>f t*u t) gi hprod0 hgi0 hprod hgi,
   actualOldQuaternionReadDerivativeProd432 f u hf0 hu0 hf hu,hgiD]
 abel
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingGaugeLogFirst432

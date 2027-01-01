import ActualOldNativeCompactRawOffset432
/-! Local original physical direct row bound: only the actual finite
contour support of the selected output is charged. The unselected
global field can be arbitrarily rough. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeLocalCompactFineRowAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (p:FC F)(R:Finset F)(hp:p.1∈R)(s E:ℝ)(hs:0≤s)(hE:0≤E)
    (hRow:∑q:F×Fin 3,|X.ell (p.1,p.2.2) q|≤E)
    (hRead:∀f∈R,chord (X.fineGroup f)≤s)
    (hZero:∀q:F×Fin 3,q.1∉R→X.ell (p.1,p.2.2) q=0):
    |X.eval.fine p|≤s*(Real.sqrt X.cd+E):=by
  classical
  let k:=fun q:F×Fin 3=>faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2
  have hK(q:F×Fin 3)(hq:q.1∈R):|k q|≤s:=
    (curvatureAbs _ _).trans (hRead q.1 hq)
  change |(if p.2.1=0 then Real.sqrt X.cd*k (p.1,p.2.2)
    else (X.ell*ᵥk) (p.1,p.2.2))|≤_
  by_cases h:p.2.1=0
  · rw [if_pos h,abs_mul,abs_of_nonneg (Real.sqrt_nonneg X.cd)]
    exact (mul_le_mul_of_nonneg_left (hK (p.1,p.2.2) hp) (Real.sqrt_nonneg X.cd)).trans (by nlinarith)
  · rw [if_neg h,Matrix.mulVec,dotProduct]
    calc
      _ ≤ ∑q:F×Fin 3,|X.ell (p.1,p.2.2) q*k q|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑q:F×Fin 3,|X.ell (p.1,p.2.2) q| * s:=by
        apply Finset.sum_le_sum
        intro q _
        by_cases hq:q.1∈R
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hK q hq) (abs_nonneg _)
        · rw [hZero q hq,zero_mul,abs_zero,zero_mul]
      _ ≤ E*s:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hRow hs
      _ ≤ _:=by nlinarith [Real.sqrt_nonneg X.cd]

theorem actualOldNativeLocalCompactNoiseRowAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(p:BC B)
    (s:ℝ)(hs:chord (X.noiseGroup p.1)≤s):
    |X.eval.noise p|≤s*Real.sqrt X.κ:=by
  change |Real.sqrt X.κ*curvature (X.noiseGroup p.1) p.2|≤_
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg X.κ),mul_comm s]
  exact mul_le_mul_of_nonneg_left ((curvatureAbs _ _).trans hs) (Real.sqrt_nonneg _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalCompactFineRowAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalCompactNoiseRowAbs432

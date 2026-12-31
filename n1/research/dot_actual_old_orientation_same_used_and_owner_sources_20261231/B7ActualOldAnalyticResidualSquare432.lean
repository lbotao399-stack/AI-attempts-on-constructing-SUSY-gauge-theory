import B7ActualOldAnalyticPairedRawEnergy432
import OriginalActualPhysicalRowPriceBinding851

/-! Exact actual SU2 short analytic physical residual squares.
Fine/noise raw analytic energy = full residual square plus
literal chord quartic. Coarse direct analytic term is negative
quartic. On true local selected no-hole rows, combine with
already weighted affine square as a difference of squares.
This is the algebraic grade-zero cancellation donor; actual
linear derivative equality and corrected numerical M/N/T
source on original strict local germ separately tracked. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap ActualSixPhysicalRows851 ActualEnergyOccurrence851
  ActualPhysicalRowPriceBinding851 ActualPhysicalRowsBuild851
  ActualNativeCurvatureChord851 ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
local notation "D"=>X.eval

/-- Literal compact direct curvature/chord relation, on the
actual fine group. No small-field approximation here. -/
theorem actualOldFineDirectNorm432(p:F)(hcd:0≤X.cd):
    (∑c:Fin 3,(D.fine (p,0,c))^2)=
      X.cd*(chord (X.fineGroup p)^2-chord (X.fineGroup p)^4/4):=by
  have hd:∀c:Fin 3,D.fine (p,0,c)=Real.sqrt X.cd*curvature (X.fineGroup p) c:=by
    intro c
    simp [Input.eval,physicalRows,faceK,Input.fineGroup]
  simp_rw [hd,mul_pow,Real.sq_sqrt hcd]
  rw [←Finset.mul_sum,curvature_chord_exact]

theorem actualOldNoiseDirectNorm432(b:B)(hκ:0≤X.κ):
    (∑c:Fin 3,(D.noise (b,c))^2)=
      X.κ*(chord (X.noiseGroup b)^2-chord (X.noiseGroup b)^4/4):=by
  have hd:∀c:Fin 3,D.noise (b,c)=Real.sqrt X.κ*curvature (X.noiseGroup b) c:=by intro c; rfl
  simp_rw [hd,mul_pow,Real.sq_sqrt hκ]
  rw [←Finset.mul_sum,curvature_chord_exact]

theorem actualOldCoarseDirectNorm432(q:C)(hcd:0≤X.cdc):
    (∑c:Fin 3,(D.coarse (q,0,c))^2)=
      X.cdc*(chord (X.coarseGroup q)^2-chord (X.coarseGroup q)^4/4):=by
  have hd:∀c:Fin 3,D.coarse (q,0,c)=Real.sqrt X.cdc*curvature (X.coarseGroup q) c:=by
    intro c
    simp [Input.eval,physicalRows,faceK,Input.coarseGroup]
  simp_rw [hd,mul_pow,Real.sq_sqrt hcd]
  rw [←Finset.mul_sum,curvature_chord_exact]

/-- Actual short analytic fine residual square with literal
compact quartic. All secondary/carry entries use original
unclipped analytic replacement, not a free square. -/
theorem actualOldAnalyticFineResidualSquare432(p:F)(hcd:0≤X.cd):
    actualOldAnalyticRawValue432 D (.inl p)=
      (∑i:Fin 2,∑c:Fin 3,
        (D.fine (p,i,c)-actualOldAnalyticPull432 D (.inl (p,i,c)))^2)/2+
      X.cd*chord (X.fineGroup p)^4/8:=by
  have h:=actualOldFineDirectNorm432 X p hcd
  simp only [actualOldAnalyticRawValue432,actualOldAnalyticFineBase432,Fin.sum_univ_two,Fin.sum_univ_three] at *
  have hr:D.r p=chord (X.fineGroup p):=rfl
  rw [hr]
  ring_nf at h ⊢
  linarith

theorem actualOldAnalyticNoiseResidualSquare432(b:B)(hκ:0≤X.κ):
    actualOldAnalyticRawValue432 D (.inr (.inl b))=
      (∑c:Fin 3,(D.noise (b,c)-actualOldAnalyticPull432 D (.inr (b,c)))^2)/2+
      X.κ*chord (X.noiseGroup b)^4/8:=by
  have h:=actualOldNoiseDirectNorm432 X b hκ
  have hr:D.n b=chord (X.noiseGroup b):=rfl
  simp only [actualOldAnalyticRawValue432,noiseBase,hr,Fin.sum_univ_three] at *
  ring_nf at h ⊢
  linarith

theorem actualOldAnalyticCoarseQuartic432(q:C)(hcd:0≤X.cdc):
    actualOldAnalyticRawValue432 D (.inr (.inr (.inl q)))=
      -(X.cdc*chord (X.coarseGroup q)^4/8):=by
  have h:=actualOldCoarseDirectNorm432 X q hcd
  have hr:D.rc q=chord (X.coarseGroup q):=rfl
  simp only [actualOldAnalyticRawValue432,actualOldAnalyticCoarseBase432,hr,
    Fin.sum_univ_two,Fin.sum_univ_three] at *
  ring_nf at h ⊢
  linarith

end Step17Source.Occupied.Marked

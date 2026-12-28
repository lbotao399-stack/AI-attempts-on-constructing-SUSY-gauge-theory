import XuGap.LocalColumns

/-!
# The odd box constant is independent of the unit of length

Only the degree and coefficient of polynomial energy growth and
the compact time profile enter the bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {w : LiftGrowth (S.cut e) Y m C}

omit [CompleteSpace H] in
theorem LiftGrowth.spatial_cont (w : LiftGrowth (S.cut e) Y m C) :
    Continuous (fun x => S.transport (oddPlace e x) (Y 0)) := by
  have h : compressed (S.cut e) (Y 0) = Y 0 := w.low
  have hc := (S.moving_regular (Y 0) e.property.1.le 1).cont.comp (oddPlace_cont e)
  simpa only [Function.comp_def,JointSpectrum.moving,one_smul,h] using hc

theorem ContinuumSector.column_average (X : ContinuumSector S L ι)
    (w : LiftGrowth (S.cut e) Y m C) (f : ContDiffBump (0:ℝ)) (x : Spatial) :
    S.cut e * X.columnAt w f x =
      ∫ t, f.normed volume t • clockMotion S (scaledClock e 0) (scaledClock e 0)
        (S.transport (oddPlace e x) (Y 0)) t := by
  let z := oddPlace e x
  have h : Commute (S.cut e) (S.move z) := (S.U_cut _ _).symm
  have hp : S.cut e * X.columnAt w f x =
      S.transport z (S.cut e * (S.oddCuts X.ground e).column w (timeBump f)) := by
    change S.cut e * S.transport z _ = _
    rw [S.transport_apply,S.transport_apply,← mul_assoc,← mul_assoc,h.eq]
    simp only [mul_assoc]
  rw [hp,LiftCuts.integral]
  change S.transport z (∫ t, f.normed volume t •
    clockMotion S (scaledClock e 0) (scaledClock e 0) (Y 0) t) = _
  rw [← (S.transport z).integral_comp_comm (timeAverage_integrable f (clockMotion_cont _ _ _ _))]
  apply integral_congr_ae
  filter_upwards with t
  rw [(S.transport z).map_smul_of_tower (f.normed volume t),S.clock_transport]

def columnBoxCost (C : ℝ) (m : ℕ) (f : ContDiffBump (0:ℝ)) :=
  2 * oddConstant 24 (2*liftCost C m (timeBump f)) (2*liftCost C m (timeBump f)) spatialKernel

def LocalColumns.frame (a : LocalColumns X w f) (hf : 4*1*f.rOut ≤ 1) :
    OddFrame H (columnBoxCost C m f) where
  D x := S.transport (oddPlace e x) (Y 0)
  cont := w.spatial_cont
  bound := ‖Y 0‖
  bounded _ := S.transport_bound _ _
  radius := 24
  M := 2*liftCost C m (timeBump f)
  N := 2*liftCost C m (timeBump f)
  smear := a.band
  P := S.cut e
  contract := (S.cut_band _).contraction
  u := (S.oddCuts X.ground e).forward
  v := (S.oddCuts X.ground e).backward
  f := f
  short := hf
  cov := X.column_average w f
  constant := le_rfl

theorem LocalColumns.box (a : LocalColumns X w f) (hf : 4*1*f.rOut ≤ 1)
    {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    ‖∫ x, boxKernel spatialKernel d 0 x • S.transport (oddPlace e x) (Y 0)‖ ≤
      columnBoxCost C m f * Real.sqrt (d 0*d 1*d 2) :=
  (a.frame hf).box hd

#print axioms XuGap.LiftGrowth.spatial_cont
#print axioms XuGap.ContinuumSector.column_average
#print axioms XuGap.LocalColumns.box

end XuGap

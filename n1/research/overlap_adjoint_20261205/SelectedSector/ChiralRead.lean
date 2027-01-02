import SelectedSector.Corner
import SelectedSector.HeatIntegral
import XuGap.OriginalU06RationalHeatFamily851
import XuGap.ActualSectorsSameRead
import XuGap.ActualJointMeasureCharacters
import XuGap.ActualPresectorChargeMove

/-! For opposite closed vectors all real translations of the
intermediate line see exactly its zero-energy compression.
Polarization and joint Fourier uniqueness give every bounded
spectral multiplier, without assuming a gap. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}

theorem crossed_read (g : ∀ j, IsTranslationGenerator S j (F.susy.P j))
    {x y : S.resolution.smooth} (hx : ∀ i, F.susy.Q i x = 0)
    (hy : ∀ i, F.susy.bar i y = 0) {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    ⟪(x:H),S.read f y⟫_ℂ = ⟪(x:H),S.read f (S.cut 0 y)⟫_ℂ := by
  refine actualSectorsSameRead S _ _ _ _ (fun p => ?_) hf
  have hb (i) : F.susy.bar i (S.translate (jointVector p) y) = 0 := by
    rw [actualPresectorBar_move S F.susy (g 0).cutoff g,hy]
    exact Subtype.ext (map_zero (S.move (jointVector p)))
  have h := crossed (F:=F) (g 0) hx hb
  change ⟪(x:H),S.move (jointVector p) y⟫_ℂ =
    ⟪(x:H),S.cut 0 (S.move (jointVector p) y)⟫_ℂ at h
  rw [JointSpectrum.move,actualJointMeasure_splitVector] at h
  rw [h,←ContinuousLinearMap.mul_apply,←(S.U_cut p 0).eq]
  rfl

omit [CompleteSpace H] in
theorem heat_zero {t : ℝ} (ht : 0 ≤ t) :
    originalU06HeatOp851 S t * S.cut 0 = S.cut 0 := by
  rw [originalU06HeatOp851,JointSpectrum.cut,←S.mul (originalWordHeatBounded851 ht)
    (energySymbol_bounded _)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ 0
  · simp [energySymbol,hp,originalWordHeatSymbol851,max_eq_right hp]
  · simp [energySymbol,hp]

omit [CompleteSpace H] in
theorem heat_fixed {u : H} (hu : S.cut 0 u = u) {t : ℝ} (ht : 0 ≤ t) :
    originalU06HeatOp851 S t u = u := by
  exact (congrArg (originalU06HeatOp851 S t) hu.symm).trans
    ((DFunLike.congr_fun (heat_zero (S:=S) ht) u).trans hu)

theorem Closed.heated {X Y : CoreField S.resolution.smooth}
    (g : ∀ j, IsTranslationGenerator S j (F.susy.P j)) (a : Closed F X) (b : Closed F Y)
    {u v : S.resolution.smooth} (hu : S.cut 0 u = u) (hv : S.cut 0 v = v)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪(X.back u:H),originalU06HeatOp851 S t (Y.act v)⟫_ℂ =
      ⟪(u:H),(X.act (Y.act v):H)⟫_ℂ := by
  have hq (i : Fin 2) : F.susy.Q i (X.back u) = 0 := by
    apply ext_inner_right ℂ
    intro w
    have hf (x y : S.resolution.smooth) : ⟪X.back x,y⟫_ℂ = ⟪x,X.act y⟫_ℂ :=
      X.reverse.formal x y
    rw [F.susy.adj,hf,← a,← F.susy.adj,
      (actualCommonGround_charge (F:=F) (g 0).cutoff u hu i).1,inner_zero_left,inner_zero_left]
  have hb (i : Fin 2) : F.susy.bar i (Y.act v) = 0 := by
    rw [b,(actualCommonGround_charge (F:=F) (g 0).cutoff v hv i).2,map_zero]
  rw [a.insert (g 0) b hu hv,originalU06HeatOp851,
    crossed_read (F:=F) g hq hb (originalWordHeatBounded851 ht)]
  exact congrArg (fun w => ⟪(X.back u:H),w⟫_ℂ) (heat_fixed ((S.cut_band 0).idem _) ht)

#print axioms XuGap.SelectedSector.crossed_read
#print axioms XuGap.SelectedSector.heat_zero
#print axioms XuGap.SelectedSector.heat_fixed
#print axioms XuGap.SelectedSector.Closed.heated
end XuGap.SelectedSector

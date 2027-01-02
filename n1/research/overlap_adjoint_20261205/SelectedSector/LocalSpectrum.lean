import SelectedSector.ModeTransfer
import SelectedSector.GridDense
import SelectedSector.Selection

/-! The physical spectral reading holds on every measurable central
cell, using only the vacuum and shifted word probes of the roster. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}
variable {R : Roster C T G}

theorem Roster.carries.localized {x y : H} {u v : ∀ l, K l}
    (h : R.carries x u) (k : R.carries y v) (A : Set Λ) (hA : MeasurableSet A) :
    Read (C.ν.restrict A) (C.p A x) u y v := by
  have he := ae_restrict_of_ae (s:=A) (h.mixed k)
  exact ⟨(h.read k).1.restrict,by rw [←integral_congr_ae he,C.pair x y A hA]⟩

variable (h : Sample R) (hs : ∀ᵐ l ∂C.ν, Translates (T l) (G l))
    (hΩ : ∀ᵐ l ∂C.ν, (T l).cut 0 (G l).vacuum = (G l).vacuum)

include h hs hΩ in
theorem Sample.grid (i : ℕ) (A : Set Λ) (hA : MeasurableSet A) (n : ℕ)
    (j k : ActualGridIndex n) :
    Read (C.ν.restrict A) (C.p A (value F (C.r i))) (fun l => value (G l) (C.r i))
      (S.U (difference n j k) (value F (C.r i)))
      (fun l => (T l).U (difference n j k) (value (G l) (C.r i))) := by
  let w := (C.r i).map fun a => a.shift (jointVector (difference n j k))
  have hr := (h.word i).localized (h.shift i n j k) A hA
  have he : (fun l => ⟪value (G l) (C.r i),value (G l) w⟫_ℂ) =ᵐ[C.ν.restrict A]
      (fun l => ⟪value (G l) (C.r i),(T l).U (difference n j k) (value (G l) (C.r i))⟫_ℂ) := by
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_of_ae hΩ] with l hl h0
    rw [value_translate (G l) hl h0]
  exact ⟨hr.1.congr he,by rw [←integral_congr_ae he,value_translate F C.move C.ground]; exact hr.2⟩

include h hs hΩ in
theorem Sample.spectral (i : ℕ) (A : Set Λ) (hA : MeasurableSet A)
    {f} (hf : Modes f) :
    SpectralRead (C.ν.restrict A) S T (C.p A (value F (C.r i))) (value F (C.r i))
      (fun l => value (G l) (C.r i)) f := by
  have hv := ((h.word i).read (h.word i)).norm_sq.1.restrict (s:=A)
  apply hf.test hv
  intro x
  refine spectral_limit hv (a:=fun n => translationWave (displace x n)) (b:=1)
    (fun n => translationWave_bounded _) (translationWave_bounded x)
    (fun n p => (translationWave_norm _ _).le) ?_ (fun n => h.grid hs hΩ i A hA n _ _)
  intro p
  have hc : Continuous (fun z : FourMomentum => translationWave z p) :=
    (timePhase_cont 1).comp (by fun_prop : Continuous (fun z : FourMomentum =>
      z.1 * p.1 + ⟪z.2,p.2⟫_ℝ))
  exact (hc.tendsto x).comp (grid_dense x)

#print axioms XuGap.SelectedSector.Roster.carries.localized
#print axioms XuGap.SelectedSector.Sample.grid
#print axioms XuGap.SelectedSector.Sample.spectral
end XuGap.SelectedSector

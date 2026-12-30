import SeaRatio.Orders
import SeaZero.Nodes

/-! Pass the fourth-power identity from real masses to the polynomial ring. Every attained interior level has a four-element subfamily. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open Polynomial
variable {ι : Type*} [Fintype ι] (d : ι → ℝ)
theorem extend_fourth {P : ℂ[X]} {p : ℝ → ℝ}
    (hp : ∀ m : ℝ, eval (m:ℂ) P = (p m:ℂ))
    (hid : ∀ m : ℝ, 0 < m → m ≤ 1 → p m ^ 4 = ∏ j, level (d j) m) :
    P^4 = ∏ j, parcel (d j) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Complex.ofReal_injective.comp grid_injective)).mono
  rintro _ ⟨i,rfl⟩
  change eval (grid i : ℂ) _ = eval (grid i : ℂ) _
  rw [eval_pow,hp,← Complex.ofReal_pow,hid _ (grid_pos i) (grid_le i),Complex.ofReal_prod,eval_prod]
  exact Finset.prod_congr rfl fun j _ => (parcel_real (d j) (grid i)).symm

theorem four_copies {P : ℂ[X]} (he : P^4 = ∏ j, parcel (d j))
    {t : ℝ} (ht : 0 < t) (hu : t < 1) (hit : ∃ i, d i = t) :
    ∃ F : Finset ι, F.card = 4 ∧ ∀ i ∈ F, d i = t := by
  obtain ⟨i,hi⟩ := hit
  have mem : i ∈ band d t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨F,hs,hc⟩ := Finset.exists_subset_card_eq
    (Nat.le_of_dvd (Finset.card_pos.mpr ⟨i,mem⟩) (band_four d he ht hu))
  exact ⟨F,hc,fun j hj => (Finset.mem_filter.mp (hs hj)).2⟩

theorem remove_level {t : ℝ} {F : Finset ι} (hc : F.card = 4) (he : ∀ i ∈ F, d i = t)
    (m : ℝ) :
    (∏ j, level (d j) m) = (∏ j ∈ Finset.univ \ F, level (d j) m) * level t m ^ 4 := by
  calc
    _ = (∏ j ∈ Finset.univ \ F, level (d j) m) * ∏ j ∈ F, level (d j) m :=
      (Finset.prod_sdiff (Finset.subset_univ F)).symm
    _ = _ := by
      rw [Finset.prod_congr (s₁:=F) (s₂:=F) (g:=fun _ => level t m) rfl
        (fun j hj => congrArg (fun s => level s m) (he j hj)),Finset.prod_const,hc]

#print axioms XuGap.SeaRatio.extend_fourth
#print axioms XuGap.SeaRatio.four_copies
#print axioms XuGap.SeaRatio.remove_level

end XuGap.SeaRatio

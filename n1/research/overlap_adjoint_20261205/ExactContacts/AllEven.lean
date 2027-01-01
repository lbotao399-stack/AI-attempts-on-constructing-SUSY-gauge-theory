import ExactContacts.EvenPatch

/-!
# The microscopic U14 assertion on all sufficiently large even tori

Both constants are independent of n. The closed entrywise radius
is a positive constant divided by n. This implies the literal
FourModes node, including its smaller closed radius.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

theorem all_even (s : Selection) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Even n →
      ∀ U : Config n, (∀ l i j, ‖fundamental (U l) i j -
        fundamental (XuGap.MagneticGrid.reference s.ε n l) i j‖ ≤ η/n) →
      (∀ β : ℝ, 0 ≤ β → 0 < Magnetic.gaugeDensity β U) ∧
      FourPositive (Magnetic.overlap U) ∧
      ∀ w, (∀ v, Magnetic.overlap U *ᵥ v = 0 → star v ⬝ᵥ w = 0) →
        (s.ε / 192 / n)^2 * ∑ i, ‖w i‖^2 ≤ ∑ i, ‖(Magnetic.overlap U *ᵥ w) i‖^2 := by
  obtain ⟨M,m,w⟩ := narrow_exists s
  obtain ⟨N,q⟩ := small_lift (M:ℝ)⁻¹ (chartPrice s)
  refine ⟨(M:ℝ)⁻¹/(‖linkMatrix‖+1),by positivity,?_⟩
  filter_upwards [even_onset s w,eventually_ge_atTop N] with n g a
  intro _ e A t
  have p := entry_patch w.1 t
  exact ⟨fun _ u => patch_gauge (q n a) p u,patch_kernel w.1 (g e) (q n a) p⟩

theorem four_modes : LatticeGap.Xi.FourModes := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨η,b,f⟩ := all_even p.s
  obtain ⟨N,q⟩ := eventually_atTop.mp (f.and (entry_small b))
  refine ⟨p.s.ε/192,N,div_pos p.s.shift.1 (by norm_num),?_⟩
  intro n _ a h
  have e : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h)
  refine ⟨XuGap.MagneticGrid.reference p.s.ε n,fun U t => ?_⟩
  obtain ⟨u,⟨d,y⟩,g⟩ := (q n a).1 e U fun l i j => (t l i j).trans (q n a).2
  exact ⟨(u 0 le_rfl).ne',d,y,g⟩

end ExactContacts.Marked

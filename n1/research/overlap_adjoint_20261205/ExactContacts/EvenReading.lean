import ExactContacts.EvenPoint
import ExactContacts.EvenAccuracy
import ExactContacts.TraceSites

/-!
# The actual four-mode law in the reference patch

The constant test identifies the sector determinant. It cancels
neither the measure of the patch nor the physical vacuum.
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

theorem identified_weight (b : Geometry) {β : ℝ} {A : Config b.n} (h : twistedGauge β A ≠ 0) :
    fourWeight A = unitMass (Magnetic.overlap A) := by
  have t := site_total b h
  rw [← form_one,actual_site_form,config_unit] at t
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) t

variable {h k : C(UnitBox,ℝ)} {ε ρ β : ℝ} {x y : CellSpace} (p : PatchChoice)

theorem Accurate.reading (b : Geometry) (t : Accurate p.s h k ε ρ b.n)
    (f : FixedLines p.s x y) (r : 0 ≤ ρ)
    {A : Config b.n} (q : A ∈ patch (XuGap.MagneticGrid.reference p.s.ε b.n) (ρ/(b.n:ℝ)))
    (e : twistedGauge β A ≠ 0) :
    (2*complementCost p.D p.s)⁻¹^(6*b.n^4-4) ≤ unitMass (Magnetic.overlap A) ∧
    ∃ u v, PairedRead (fineOccupied (seam A) 1) u v ∧
      ‖modeRead h k u v-continuumPair h k x y‖ < ε ∧
      ∀ c : ℝ, barePair (plusKet b.n) (fineKet A) (sampleBox b.n h) (sampleBox b.n k) c =
        (c:ℂ)^2*((unitMass (Magnetic.overlap A):ℂ) * modeRead h k u v) := by
  let d := centeredFine e (chart_positive p.s).le r (reference_chart p.s b.n) q
  have hn : 0 < (b.n:ℝ) := by exact_mod_cast NeZero.pos b.n
  have y₀ := own_center (XuGap.MagneticGrid.reference p.s.ε b.n) (by positivity : 0 < (b.n:ℝ)⁻¹^4)
  obtain ⟨a,size,j⟩ := t.size.control d y₀
  obtain ⟨u,v,z,g⟩ := t.frame a f
  obtain ⟨w,Z,⟨ord⟩⟩ := reading_exists d j (fine_transport A)
  obtain ⟨_,v₀,ev⟩ := fine_choice A
  rw [reading_size d Z] at size
  have hs := t.size.eight
  have b₄ : 16 ≤ b.n^4 := Nat.pow_le_pow_left (show 2 ≤ b.n by omega) 4
  have bd := point_det ord (injective_det Z j) (complementCost_pos p.p.le p.s)
    (t.size.point d a p.p.le (p.loops b.n _ y₀)) (by omega)
  obtain ⟨det,all⟩ := determinant_four ord (show d.C₀ = 0 from rfl) j size z A v₀ ev
  rw [identified_weight b e] at det
  rw [det,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (unit_nonnegative _),
    show w = 6*b.n^4-4 by omega] at bd
  have h₀ : d.F = fineOccupied (seam A) 1 :=
    centered_projection e (chart_positive p.s).le r (reference_chart p.s b.n) q
  rw [h₀] at z
  refine ⟨bd,u,v,z,g,fun c => ?_⟩
  rw [← identified_weight b e]
  exact all _ _ c

end ExactContacts.Marked

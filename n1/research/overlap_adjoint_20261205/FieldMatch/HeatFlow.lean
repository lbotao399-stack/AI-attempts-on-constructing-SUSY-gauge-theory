import HeatSlices
import LocalBounds.CanonicalTranslation

/-!
# Matching both clocks to the original smooth-core translation group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

variable {T e : ℝ}

omit [CompleteSpace H] in
theorem heat_phase (S : JointSpectrum H) (ht : 0 < T) (j : ℕ) (u : ℝ) :
    (heatClock T j).group S (T*u) * S.read (heatSlice T j) =
      S.read (heatSlice T j) * S.U (u,0) := by
  unfold SliceClock.group JointSpectrum.U
  have a := (heatClock T j).phase_bounded (T*u)
  have b := heatSlice_bdd T j
  have c := translationWave_bounded (u,0)
  rw [← S.mul a b,← S.mul b c]
  apply S.congr (a.product b) (b.product c)
  intro x hx
  unfold heatSlice sliceSymbol
  split
  next h =>
    have lo : (j:ℝ) ≤ x.1/T := by
      rcases h.1 with rfl|k
      · rw [Nat.cast_zero]
        exact div_nonneg ((norm_nonneg _).trans hx) ht.le
      exact k.le
    have val : (heatClock T j).value x = x.1/T :=
      (congrArg (min ((j:ℝ)+1)) (max_eq_right lo)).trans (min_eq_right h.2)
    simp only [val,mul_one,one_mul,translationWave,inner_zero_left,add_zero,timePhase]
    rw [show T*u*(x.1/T) = u*x.1 by field_simp; ring]
  simp

omit [CompleteSpace H] in
theorem heat_phase_low (S : JointSpectrum H) (ht : 0 < T) (u : ℝ) :
    S.cut T * (heatClock T 0).group S (-(T*u)) = S.U (-u,0) * S.cut T := by
  have h := heat_phase S ht 0 (-u)
  rw [heatSlice_zero ht,mul_neg] at h
  exact ((S.borel_commute (energySymbol_bounded T) ((heatClock T 0).phase_bounded (-(T*u)))).eq.trans h).trans
    (S.borel_commute (energySymbol_bounded T) (translationWave_bounded (-u,0))).eq

theorem heat_motion_block (hg : S.cut 0 Ω = Ω) (ht : 0 < T) (j : ℕ) (u : ℝ)
    (Y : ℕ → H →L[ℂ] H) :
    (heatCuts hg ht).block Y j (T*u) =
    S.read (heatSlice T j) * (S.U (u,0) * Y j * S.U (-u,0)) * S.cut T := by
  change (heatClock T j).group S (T*u) *
    (S.read (heatSlice T j) * Y j * S.cut T) *
    (heatClock T 0).group S (-(T*u)) = _
  rw [← mul_assoc,← mul_assoc,heat_phase S ht,mul_assoc _ (S.cut T),heat_phase_low S ht]
  simp only [mul_assoc]

theorem heat_point_orbit (m : Motion s) (A : Point s) (he : 0 < e) (x : Spacetime) :
    (m.tr e).orbit (A.block e) x = m.U (-x) * A.block e * m.U x := by
  have hl : (m.tr e).L x * s.P e = m.U (-x) * s.P e :=
    ContinuousLinearMap.ext (Compose.cut_left m he x)
  have hR : s.P e * (m.tr e).R x = s.P e * m.U x := by
    rw [(ambient_reduce m he.le x).eq]
    exact ContinuousLinearMap.ext (m.right e he x)
  have k : A.block e = s.P e * (A.block e * s.P e) := A.restrict he le_rfl
  rw [Translations.orbit,k,← mul_assoc,hl]
  simp only [mul_assoc,hR]

#print axioms XuGap.EnergyUnits.heat_phase
#print axioms XuGap.EnergyUnits.heat_phase_low
#print axioms XuGap.EnergyUnits.heat_motion_block
#print axioms XuGap.EnergyUnits.heat_point_orbit

end EnergyUnits
end XuGap

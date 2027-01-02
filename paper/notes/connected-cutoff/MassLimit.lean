import MassSource
import MassZero

/-! # The heat comparison from a compensated complex vacuum

The bound is placed on the empty source only. The scalar may vary with
the cutoff and with the complex mass. No bounds for its derivatives are
assumed. The integration law is unchanged for every insertion.
-/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection Filter
open scoped Topology
noncomputable section
variable {k : ℕ} (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
variable (cut : ∀ j, Lattice (n j)) (μ : ∀ j, Measure (GaugeField (n j * 2)))
variable [∀ j, IsFiniteMeasure (μ j)] (l : Fin k → Field)
variable (Z : ℕ → Matrix Field Field ℂ)
variable {b c : ℕ} {A : ℝ} (ha : 0 ≤ A)
variable (h : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j, Regular (fermionLinks U))
variable (h0 : ∀ᶠ j in atTop, 0 < massPartition (cut j) (μ j) 0)
variable (hz : ∀ᶠ j in atTop, ∀ i, (∑ a, ‖Z j (l i) a‖) ≤ A * ((n j).val:ℝ)^c)
include hn ha h h0 hz

theorem heat_limit_of_residual (B : ℕ → ℂ → ℂ)
    (he : ∀ᶠ j in atTop, ∀ z : ℂ, ‖z‖ < (((n j).val:ℝ)^b)⁻¹ →
      ‖Complex.exp (-B j z) *
        (∫ U, pfaffian (pairs (n j)) (onSpin chargeConj *
          (z • (1 : FieldOp (n j)) + (1-z) • overlap (cut j) (fermionLinks U))) /
            pfaffian (pairs (n j)) (onSpin chargeConj) ∂μ j) /
          (massPartition (cut j) (μ j) 0 : ℂ) - 1‖ < 1)
    (g : ∀ j, (Fin k → Lattice (n j)) → ℂ)
    {s : ℕ} {D : ℝ} (hd : 0 < D)
    (hg : ∀ᶠ j in atTop, (∑ x, ‖g j x‖) ≤ D * ((n j).val:ℝ)^s) :
    Tendsto (fun j => ∑ x : Fin k → Lattice (n j), g j x *
      (heatMoment (cut j) (μ j) (column x l (Z j)) / heatMoment (cut j) (μ j) (fun _ => 1) -
       baseMoment (cut j) (μ j) (column x l (Z j)) / baseMoment (cut j) (μ j) (fun _ => 1)))
       atTop (𝓝 0) := by
  obtain ⟨m,b',d,C,hc,hm⟩ := (mass_disk_iff n hn cut μ h h0).mpr
    ⟨b,by
      filter_upwards [h,he] with j hj hje
      exact massVacuum_disk_of_residual (cut j) hj (B j) hje⟩
  refine heat_joint_limit (b:=b') (d:=d) n hn cut μ m l Z ha hc h h0 ?_ hz ?_ g hd hg
  · exact hm.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1⟩
  exact hm.mono fun _ a => a.2.2.2

end
end Paper.Occupied

import ChargeLimit.Boost
import ChargeLimit.EnergyDensity
import ChargeLimit.LorentzVolume
import ChargeLimit.CompactVectors

/-! The complete vector of upper-Weyl vacuum responses transforms
covariantly. This is proved with *one fixed compact insertion* at a
time. A vanishing vacuum limit for the charge is never used. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
namespace ChargeLimit.Physical.Cells
open Frames
variable {T : QuantumTheory} {z y : ℂ}

def tensor (V : Kinematics T) (z y : ℂ) (μ : Fin 4) : Pauli.M :=
  Matrix.of fun α β => coefficient V z y α μ (Fin.castAdd 2 β)

def insertion (T : QuantumTheory) (z y : ℂ) (f : Test) (μ : Fin 4) (β : Fin 2) :=
  currentStar T z y μ (Fin.castAdd 2 β) f

theorem local_tensor (W : IsWightman T) (c : conserved T z y)
    (α β : Fin 2) (μ : Fin 4) {f : Test} (hf : HasCompactSupport (⇑f))
    (hm : (∫ x, f x) = 1) :
    ∀ᶠ n in atTop, anti (kin W) (source c α n) (insertion T z y f μ β) =
      tensor (kin W) z y μ α β := by
  have h := response W c standard α μ (Fin.castAdd 2 β) hf
  simp only [hm,star_one,one_mul] at h
  unfold source insertion tensor
  exact h

theorem tilted_tensor (W : IsWightman T) (c : conserved T z y)
    (A : Spin) (α β : Fin 2) {f : Test} (hf : HasCompactSupport (⇑f))
    (hm : (∫ x, f x) = 1) :
    ∀ᶠ n in atTop, anti (kin W) (transported (kin W) c 0 A α n)
      (∑ μ, Frames.row A 3 μ • insertion T z y f μ β) =
      (∑ μ, Frames.row A 3 μ • tensor (kin W) z y μ) α β := by
  have hs (μ : Fin 4) := SpinLaw.odd (kin W) 0 A (spin_law (kin W) c) α
    (star_odd T z y μ (Fin.castAdd 2 β)) hf
  filter_upwards [eventually_all.mpr hs,
    eventually_all.mpr fun μ => local_tensor W c α β μ hf hm] with n h e
  let K := fun μ => insertion T z y f μ β
  exact (shell_pair (kin W) A _ _ K h).symm.trans (rest_pair (kin W) A _ K _ α β e)

lemma transported_eval (V : Kinematics T) (c : conserved T z y) (A : Spin)
    (α : Fin 2) (n : ℕ) :
    transported V c 0 A α n = ∑ i, (A⁻¹).val α i • pull V 0 A (source c i n) := rfl

lemma transport_insertion (V : Kinematics T) (z y : ℂ) (A : Spin) (f : Test) (β : Fin 2) :
    (∑ j, star ((A⁻¹).val β j) • pull V 0 A (insertion T z y f 3 j)) =
      ∑ μ, Frames.row A 3 μ • insertion T z y (tilt 0 A f) μ β := by
  unfold insertion
  exact transport_star V 0 A z y β f

theorem spin_tensor (W : IsWightman T) (c : conserved T z y)
    (A : Spin) (α β : Fin 2) {f : Test} (hf : HasCompactSupport (⇑f))
    (hm : (∫ x, f x) = 1) :
    ∀ᶠ n in atTop, anti (kin W) (transported (kin W) c 0 A α n)
      (∑ μ, Frames.row A 3 μ • insertion T z y (tilt 0 A f) μ β) =
      ((A⁻¹).val * tensor (kin W) z y 3 * (A⁻¹).valᴴ) α β := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    local_tensor W c i j 3 hf hm] with n he
  have h := boost_pair (kin W) A (fun i => source c i n) (insertion T z y f 3)
    (tensor (kin W) z y 3) he α β
  rw [transport_insertion,← transported_eval] at h
  exact h

theorem tensor_covariant (W : IsWightman T) (c : conserved T z y) :
    Pauli.Covariant (tensor (kin W) z y) := by
  intro B
  ext α β
  have hf : HasCompactSupport (⇑(tilt 0 B⁻¹ (tile standard))) :=
    CompactVectors.push_compact _ _ (tile_compact standard)
  have hm : (∫ x, tilt 0 B⁻¹ (tile standard) x) = 1 := by rw [tilt_integral,tile_integral]
  obtain ⟨n,he,ht⟩ := ((spin_tensor W c B⁻¹ α β (tile_compact standard)
    (tile_integral standard)).and (tilted_tensor W c B⁻¹ α β hf hm)).exists
  rw [inv_inv] at he
  exact he.symm.trans ht

end ChargeLimit.Physical.Cells

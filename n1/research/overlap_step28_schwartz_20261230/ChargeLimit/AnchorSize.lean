import ChargeLimit.AnchorMeasurement

/-! Exact recovery of the three coefficient magnitudes and the phase-invariant size from finitely many evaluations. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

lemma strength_eq (hs : p.Signal (vacuumNumber (kinBase W)))
    (hu : p.Solves (vacuumNumber (kinBase W)) u) :
    p.strength (vacuumNumber (kinBase W)) = ‖u 0‖ := by
  obtain ⟨⟨ht,_⟩,_,hn⟩ := (p.signal_iff W).mp hs
  have hd := (p.equations W hu).1
  rw [strength,p.root_energy _ hu,p.amplitude_eq]
  rw [div_eq_iff (fun h => hn (by rw [Frame.energy,h,zero_pow (by decide : 2 ≠ 0)]))]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact p.scaled_energy _ ht hd

lemma response_eq (hs : p.Signal (vacuumNumber (kinBase W)))
    (hu : p.Solves (vacuumNumber (kinBase W)) u) :
    p.responseSize (vacuumNumber (kinBase W)) = ‖u 2‖ := by
  obtain ⟨ht,hb⟩ := ((p.signal_iff W).mp hs).1
  obtain ⟨hd,ha,_⟩ := p.equations W hu
  let V := kinBase W
  have he : (p.frame V).changeAt ![0,0,1] = -(p.frame V).b := by
    simp [Frame.changeAt,Frame.act]
  have hc : (p.frame V).changeAt (p.basis (vacuumNumber V)) =
      (p.frame V).act (p.basis (vacuumNumber V)) := by simp [Frame.changeAt,basis]
  have ht' : (p.frame V).act u =
      u 0 • (p.frame V).act (p.basis (vacuumNumber V)) := by
    simp [Frame.act,basis,smul_add,mul_smul,p.parallel V ht hd]
  rw [responseSize,p.strength_eq W hs hu,p.root_change W,p.root_change W,he,norm_neg,
    div_eq_iff (norm_ne_zero_iff.mpr hb),hc,← norm_smul,← ht',sub_eq_zero.mp ha,norm_smul]

lemma size_eq (hs : p.Signal (vacuumNumber (kinBase W)))
    (hu : p.Solves (vacuumNumber (kinBase W)) u) :
    p.size (vacuumNumber (kinBase W)) = ‖u‖ := by
  have he := p.parallel (kinBase W) ((p.signal_iff W).mp hs).1.1 (p.equations W hu).1
  rw [size,p.strength_eq W hs hu,p.response_eq W hs hu,← norm_mul,← he]
  have h (i : Fin 3) : (![‖u 0‖,‖u 1‖,‖u 2‖] : Fin 3 → ℝ) i = ‖u i‖ := by
    fin_cases i <;> rfl
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      rw [h,Real.norm_eq_abs,abs_norm]; exact norm_le_pi_norm u i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have ht := norm_le_pi_norm (![‖u 0‖,‖u 1‖,‖u 2‖] : Fin 3 → ℝ) i
  rwa [h,Real.norm_eq_abs,abs_norm] at ht

end Port

end ChargeLimit.Stability

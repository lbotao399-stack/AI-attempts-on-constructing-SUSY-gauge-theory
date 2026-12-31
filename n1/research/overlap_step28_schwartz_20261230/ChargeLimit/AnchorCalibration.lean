import ChargeLimit.AnchorSignal

/-! At a zero of the three probes, the numerical signal gives a calibrated frame. Conversely a true fit with nonzero response supplies the signal as soon as both basis vectors are detected. -/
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

lemma equations (hu : p.Solves (vacuumNumber (kinBase W)) u) :
    (p.frame (kinBase W)).div u = 0 ∧ (p.frame (kinBase W)).changeAt u = 0 ∧
      ((p.frame (kinBase W)).energy u : ℂ) = p.driftAt (vacuumNumber (kinBase W)) := by
  have hd := hu 0
  have ha := hu 1
  have he := hu 2
  rw [p.divergence W,Complex.ofReal_eq_zero,sq_eq_zero_iff,norm_eq_zero] at hd
  rw [p.variation W,Complex.ofReal_eq_zero,sq_eq_zero_iff,norm_eq_zero] at ha
  rw [p.diagonal,sub_eq_zero] at he
  exact ⟨hd,ha,he⟩

lemma calibrate (hs : p.Signal (vacuumNumber (kinBase W)))
    (hu : p.Solves (vacuumNumber (kinBase W)) u) : (p.frame (kinBase W)).Calibrated u := by
  obtain ⟨⟨ht,hb⟩,hn,_⟩ := (p.signal_iff W).mp hs
  obtain ⟨hd,ha,he⟩ := p.equations W hu
  have hp : (p.frame (kinBase W)).energy u ≠ 0 := fun h => hn (he.symm.trans (by rw [h]; rfl))
  refine ⟨?_,lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp),hd,ha,ht,hb⟩
  intro hz
  apply hp
  rw [p.scaled_energy _ ht hd,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]

theorem signal (hl : LocalMoments m) (hp : p.Visible m) (hu : p.Solves m u) (hw : u 2 ≠ 0) :
    p.Signal m := by
  obtain ⟨T,W,_,hm⟩ := model hl
  rw [← hm] at hp hu ⊢
  obtain ⟨ht,hb⟩ := (p.visible_iff W).mp hp
  obtain ⟨hd,ha,he⟩ := p.equations W hu
  have hn := (Frame.energised hb hw ha).ne'
  refine (p.signal_iff W).mpr ⟨⟨ht,hb⟩,he ▸ Complex.ofReal_ne_zero.mpr hn,?_⟩
  intro hz
  apply hn
  rw [p.scaled_energy _ ht hd,hz,mul_zero]

def Bound (m : Word → ℂ) (u : Fit) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : Fit) (ε : ℝ), (∀ i, ‖atFit m (p.probe i) x‖ ≤ ε) →
    ∃ t : ℂ, ‖t‖ = 1 ∧ ‖x - t • u‖ ≤ C * Real.sqrt ε

lemma frame_bound (hp : p.Signal (vacuumNumber (kinBase W)))
    (hu : p.Solves (vacuumNumber (kinBase W)) u) :
    p.Bound (vacuumNumber (kinBase W)) u ((p.frame (kinBase W)).bound u) := by
  have hc := p.calibrate W hp hu
  refine ⟨hc.bound_pos,fun x ε h => hc.estimate ?_ ?_ ?_⟩
  · simpa only [p.div_norm W,Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (h 0)
  · simpa only [p.change_norm W,Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (h 1)
  simpa only [p.energy_diff _ x u (hu 2)] using Real.sqrt_le_sqrt (h 2)

theorem stability (hl : LocalMoments m) (hp : p.Signal m) (hu : p.Solves m u) :
    ∃ C, p.Bound m u C := by
  obtain ⟨T,W,_,hm⟩ := model hl
  rw [← hm] at hp hu ⊢
  exact ⟨_,p.frame_bound W hp hu⟩

theorem phase (hl : LocalMoments m) (hp : p.Signal m) (hu : p.Solves m u) (hx : p.Solves m x) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ x = t • u := by
  obtain ⟨C,_,h⟩ := p.stability hl hp hu
  obtain ⟨t,ht,he⟩ := h x 0 (by intro i; rw [hx i,norm_zero])
  rw [Real.sqrt_zero,mul_zero] at he
  exact ⟨t,ht,sub_eq_zero.mp (norm_eq_zero.mp (he.antisymm (norm_nonneg _)))⟩

end Port

end ChargeLimit.Stability

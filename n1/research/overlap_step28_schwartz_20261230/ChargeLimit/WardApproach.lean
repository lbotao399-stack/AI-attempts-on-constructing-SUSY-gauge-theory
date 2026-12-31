import ChargeLimit.WardOriginal
import ChargeLimit.CenterReflection

/-! Approach any ordered two-letter reading with cut wave
packets in the original Wightman realization. Keep the
individual field phases, including those for mixed components. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes GNS
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

theorem phase_limit (W : IsWightman T) {l : Fin k → Paper.Field}
    {v : Fin k → Test} (hv : ∀ j, HasCompactSupport (⇑(v j)))
    (ho : TimeOrdered (packetTest v)) :
    Tendsto (fun n => vacuumNumber (kin W) (cutWord l hv n)) atTop
      (𝓝 (T.schwinger l (packetTest v) / factor l)) := by
  have p : WightmanData (sector T) := numbers_of_sector W (fun _ _ _ _ => rfl)
  have he : T.schwinger l (packetTest v) = (sector T).get l (packetTest v) := rfl
  rw [he,euclidean_agrees p _ _ _ ho]
  have hT := p.wightman p.energy
  have hs := (represents_distribution (Physical.base hT) l).smearing hT.spectrum hv ho
  have hp : vacuumNumber (kin W) = vacuumNumber (Physical.kinBase (Physical.base hT)) := by
    rw [p.number]
    exact funext fun w => (sector_moment W w).symm
  rw [hp]
  change Tendsto _ _ (𝓝 (project l
    (continuation (frequency (distribution (sector T).moment l))) (packetTest v) / factor l))
  rw [← p.number (Physical.kinBase (Physical.base hT))]
  have hpr (F : ComplexPoints k → ℂ) : project l F (packetTest v) / factor l =
      ∫ x, packet v x * F (Paper.euclidean x) := by
    rw [div_eq_iff (factor_ne l),project,← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)
  rw [hpr]
  exact hs

def pairAt (D : Data) (a b : Paper.Field) (f g : Test) :=
  D.get (append (first a) b) (packetTest (twoSlots f g)) / factor (append (first a) b)

lemma pair_factor (a b : Paper.Field) :
    factor (append (first a) b) = timeFactor a * timeFactor b := by
  rw [factor_append]
  simp [factor,first]

end ChargeLimit.LatticeWard

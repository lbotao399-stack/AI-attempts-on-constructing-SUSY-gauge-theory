import SelectedSector.FittedTrajectory
import SelectedSector.StationaryMoment

/-! One ordinary kinetic reading per level suffices. The thermal
response uses twice the same matter moment. The subtraction then
holds for every pair of planes, including complementary planes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {x δ κ : ℝ}

structure MomentRead (M : Mesh) (i : ℕ) (T : Tuning M.oldDepth x δ κ)
    (Cg Cf E : ℝ) where
  ug : ℕ → ℝ
  matter : ℕ → (Fin 4 → Fin 4) → ℝ
  metric : ℕ → (Fin 4 → Fin 4) → ℝ
  proper : ∀ j < M.oldDepth, properMoment (matter j)
  reversal : ∀ j < M.oldDepth, reflectedMoment (matter j)
  unit : ∀ j < M.oldDepth, unitSymbol (metric j)
  anchor : ∀ j < M.oldDepth, matter j ![0,1,0,1] -
    ((T.packet.m j).re - ug j) * (metric j ![0,1,0,1] / 2) = 0
  H : ℕ → ℝ → ℝ
  J : ℕ → ℝ
  gauge : ∀ j ≤ M.oldDepth, ∀ᶠ d in 𝓝[>] (0:ℝ), |H j d| ≤ Cg
  restricted : ∀ j < M.oldDepth,
    Tendsto (fun d => H (j+1) d - H j (M.oldRatio*d)) (𝓝[>] (0:ℝ))
      (𝓝 (ug j + 11 * Real.log M.oldRatio / (3 * Real.pi^2)))
  thermal : ∀ j ≤ M.oldDepth,
    |J j - 2/(3 * Real.pi^2) * Real.log (M.sideAt i j)| ≤ Cf
  comparison : ∀ j < M.oldDepth, |J j + 2*matter j ![0,1,0,1] - J (j+1)| ≤
    E * ((1 + Real.log (M.sideAt i j)) / (M.sideAt i j))
  error_nonneg : 0 ≤ E
  radius : T.packet.r M.oldDepth ≤ M.outerRadius x

variable {M : Mesh} {i : ℕ} {T : Tuning M.oldDepth x δ κ} {Cg Cf E : ℝ}
    (R : MomentRead M i T Cg Cf E)

theorem MomentRead.full (j : ℕ) (hj : j < M.oldDepth) :
    removed (R.matter j) (R.metric j) ((T.packet.m j).re - R.ug j) :=
  ((R.proper j hj).unique_removal (R.reversal j hj) (R.unit j hj)).mpr
    ((R.unit j hj).anchor.mp (R.anchor j hj))

def MomentRead.rows : StationaryRead M i T Cg Cf E where
  ug := R.ug
  uf j := 2 * R.matter j ![0,1,0,1]
  actual j hj := by
    have h := ((R.proper j hj).removed_iff (R.unit j hj)).mp (R.full j hj)
    linarith [h.1]
  H := R.H
  J := R.J
  gauge := R.gauge
  restricted := R.restricted
  thermal := R.thermal
  comparison := R.comparison
  error_nonneg := R.error_nonneg
  radius := R.radius

variable (A : Schedule atTop (fun _ : ℕ => (atTop : Filter ℕ)))

theorem Schedule.of_moments (d : ℕ) (h : ∃ Cg Cf E, ∀ᶠ t in atTop,
    Nonempty (MomentRead (A.mesh t) (A.index d) (A.fit d t) Cg Cf E)) : A.readings d := by
  obtain ⟨Cg,Cf,E,h⟩ := h
  exact ⟨Cg,Cf,E,h.mono (fun _ h₁ => h₁.map MomentRead.rows)⟩

#print axioms XuGap.SelectedSector.MomentRead
#print axioms XuGap.SelectedSector.MomentRead.full
#print axioms XuGap.SelectedSector.MomentRead.rows
#print axioms XuGap.SelectedSector.Schedule.of_moments
end XuGap.SelectedSector

import ChargeLimit.AdapterEven
import ChargeLimit.AdapterEndpoint
import ChargeLimit.AdapterSource

/-! The averaged density coefficient is observably different from its negation on actual positive Wilson data. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

/-- Coefficient of the turn field, including the response sign,
averaging and β/4 normalization. -/
def literal (β : ℝ) (w : Weight N) (x : Lattice N) (i : Fin 4) (a : Fin 3)
    (U : GaugeField (N*2)) : ℝ :=
  (4/β)/2 * (-score false w (coarse false x i) a U + score true w (coarse true x i) a U)

/-- The old positive left and positive right logarithmic derivatives. -/
def ward (β : ℝ) (w : Weight N) (x : Lattice N) (i : Fin 4) (a : Fin 3)
    (U : GaugeField (N*2)) : ℝ :=
  (4/β)/2 * (logSlope false w (coarse false x i) a U + logSlope true w (coarse true x i) a U)

theorem coefficient (β : ℝ) (w : Weight N) (x : Lattice N) (i : Fin 4)
    (a : Fin 3) (U : GaugeField (N*2)) : literal β w x i a U = 2 * ward β w x i a U := by
  simp only [literal,ward,slope,speed,Bool.false_eq_true,↓reduceIte]
  ring

theorem witness (hc : IsCutoff c) (hb : 0 < β) (x : Lattice N) (i : Fin 4) (a : Fin 3) :
    ∃ U : GaugeField (N*2), 0 < wilsonWeight β c U ∧ Regular (fermionLinks U) ∧
      0 < ward β (wilsonFamily N β hc) x i a U ∧
      literal β (wilsonFamily N β hc) x i a U ≠ -2 * ward β (wilsonFamily N β hc) x i a U := by
  obtain ⟨t,_,hp,hs⟩ := decline hc β false (coarse false x i) a
  let w := wilsonFamily N β hc
  let U := spike x i a t
  refine ⟨U,hp,w.regular U hp.ne',?_⟩
  have hl : 0 < literal β w x i a U := by
    change 0 < (4/β)/2 * (-score false w (coarse false x i) a U +
      score true (wilsonFamily N β hc) (coarse true x i) a (spike x i a t))
    rw [resting,add_zero]
    exact mul_pos (by positivity) (neg_pos.mpr hs)
  rw [coefficient] at hl
  rw [coefficient]
  change 0 < ward β w x i a U ∧ 2 * ward β w x i a U ≠ -2 * ward β w x i a U
  constructor <;> linarith only [hl]

end ChargeLimit.Adapter

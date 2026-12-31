import ChargeLimit.SectorGenerator

/-! Continuity of the one-body action on each row of the table. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

def Stable (L : Regulators) (C : MatrixZ) : Prop :=
  ∃ A : ℕ → MatrixZ, (∀ᶠ n in atTop, Implements (A n) (L.Z n)) ∧
    ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (C i j))

theorem generator_tendsto {A : ℕ → MatrixZ} {C : MatrixZ}
    (hc : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (C i j)))
    {v : ℕ → Rows k} {w : Rows k}
    (hv : ∀ l, Tendsto (fun n => v n l) atTop (𝓝 (w l))) (l : Fin k → Paper.Field) :
    Tendsto (fun n => generator (A n) (v n) l) atTop (𝓝 (generator C w l)) := by
  unfold generator
  apply tendsto_finsetSum
  intro i _
  exact tendsto_finsetSum _ fun j _ => (hc (l i) j).mul (hv _)

def Respects (Z : MatrixZ) : Prop := ∀ i j, Z i j ≠ 0 → charge i = charge j

def chargeMatrix : MatrixZ := Matrix.diagonal fun i => (charge i:ℂ)

lemma Respects.implements (h : Respects Z) : Implements chargeMatrix Z := by
  intro i j
  rw [chargeMatrix,Matrix.diagonal_mul]
  by_cases h0 : Z i j = 0
  · rw [h0,mul_zero,mul_zero]
  rw [h i j h0]

theorem stable_of_respects (h : ∀ᶠ n in atTop, Respects (L.Z n)) :
    Stable L chargeMatrix :=
  ⟨fun _ => chargeMatrix, h.mono fun _ hn => hn.implements,
    fun _ _ => tendsto_const_nhds⟩

end ChargeLimit.Sector

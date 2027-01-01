import ChargeLimit.Periodic.Loss

/-! A volume-independent constant for all periods N ≥ 4, all transverse pairs and all nonzero amplitudes in the prescribed range. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq)
variable {p : Plaq N} {x : Lattice N}
open BoxLaw (matterRatio)
open Thermal.Vacuum (curvature secant)
variable {T : Massless.Chart}

def Estimate (N : ℕ+) (i j : Fin 4) (m t K : ℝ) : Prop :=
  Secant.Regular N i j m t ∧
  |Secant.gauge N i j m t - Holonomy.gauge N i j m| ≤
    loss N t K (Holonomy.gauge N i j m) ∧
  |Secant.joint N i j m t - Holonomy.combined N i j m| ≤
    loss N t K (Holonomy.combined N i j m)

lemma on_range (hm : 0 < m) (hn : 4 ≤ N.val) (e : i ≠ j) (hz : t ≠ 0)
    (ht : |t| * (N.val:ℝ)^2 < margin m T) :
    Estimate N i j m t (jointCap m T) := by
  obtain ⟨hu,hv,hd⟩ := inside ht
  have hd' := hd.trans (half_lt_self (disk_pos N m))
  have hp := fermion_pos i j hv
  have hk := jointCap_pos m T
  refine ⟨⟨regular i j hm (by simpa using disk_pos N m),regular i j hm hd',hp,
    div_pos (mul_pos (hp.2 false) (hp.2 true)) (pow_pos hp.1 _),cost_pos (by omega) e hz hu⟩,
    ?_,loss_bound hn e hz hu hk (joint_remainder i j hm hz hv hd)⟩
  apply loss_bound hn e hz hu hk (A:=RealWave.waves N i j (mesh N*m))
  exact (taylor i j hm hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (matterCap_pos T).le)
      (by positivity)) (by positivity))

theorem finite (hm : 0 < m) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {N : ℕ+}, 4 ≤ N.val →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {t : ℝ}, t ≠ 0 → |t| * (N.val:ℝ)^2 < δ →
        Estimate N i j m t K := by
  obtain ⟨S⟩ := Massless.uniform
  exact ⟨margin m S,jointCap m S,margin_pos m S,jointCap_pos m S,
    fun {_} hn {_ _} e {_} hz ht => on_range hm hn e hz ht⟩

end ChargeLimit.VectorLoop.WindowBound

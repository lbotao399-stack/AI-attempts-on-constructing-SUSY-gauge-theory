import ChargeLimit.GMCommon

/-! A single tail estimate handles the common domain and both narrow boundary differences. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}

structure Far (i j : Fin 4) (m R D : ℝ) : Prop where
  one : 1 ≤ R
  nn : 0 ≤ D
  grid : ∀ {N : ℕ+} {x : Space}, R ≤ ‖x‖ → x ∈ boxes N →
    |value i j m (mesh N) (sample x)| ≤ D/‖x‖^4
  cube : ∀ {N : ℕ+} {x : Space}, R ≤ ‖x‖ → x ∈ rect N →
    |coefficient i j (mesh N) m x| ≤ D/‖x‖^4
  diff : ∀ {N : ℕ+} {x : Space}, R ≤ ‖x‖ → x ∈ overlap N →
    |value i j m (mesh N) (sample x) - coefficient i j (mesh N) m x| ≤ D/‖x‖^5

lemma coefficient_bound (hb : ∀ p ∈ strip, |profile i j p| ≤ D)
    (hr : 0 < r) (ha : base h m r y ∈ strip) :
    |coefficient i j h m y| ≤ D/r^4 := by
  rw [c_scale hr,abs_div,abs_of_pos (pow_pos hr _)]
  exact div_le_div_of_nonneg_right (hb (base h m r y) ha) (pow_pos hr 4).le

theorem far (hm : 0 < m) (i j : Fin 4) : ∃ R D, Far i j m R D := by
  obtain ⟨δ,C,hc⟩ := control i j
  obtain ⟨D,hD,hb⟩ := strip_bound i j
  have hd := hc.small
  have hn := hc.pos
  let R := max (4:ℝ) (max m δ⁻¹)
  have h₁ : 4 ≤ R := le_max_left _ _
  have h₂ : m ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : δ⁻¹ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hs {N : ℕ+} {x : Space} (hr : R ≤ ‖x‖) (hx : x ∈ boxes N) :=
    active hm (h₂.trans hr) (h₁.trans hr) (Or.inl hx) (sample_zone hx) (near x)
  have ht {N : ℕ+} {x : Space} (hr : R ≤ ‖x‖) (hx : x ∈ rect N) :=
    active hm (h₂.trans hr) (h₁.trans hr) (Or.inr hx) hx
      (by simp : ‖x-x‖ ≤ 2)
  have hz {N : ℕ+} {x : Space} (hr : R ≤ ‖x‖) (hx : x ∈ boxes N) :=
    hc.scaled (h:=mesh N) (m:=m) (x:=sample x) (hm.trans_le (h₂.trans hr)) ((inv_le_comm₀ (hm.trans_le (h₂.trans hr)) hd).mpr
      (h₃.trans hr)) (hs hr hx)
  refine ⟨R,3*C+D,by linarith,by positivity,?_,?_,?_⟩
  · intro N x hr hx
    have hp := hm.trans_le (h₂.trans hr)
    have hh := abs_sub_le (value i j m (mesh N) (sample x)) (coefficient i j (mesh N) m (sample x)) 0
    rw [sub_zero,sub_zero] at hh
    refine hh.trans ((add_le_add (hz hr hx) (coefficient_bound hb hp (hs hr hx))).trans ?_)
    have hv : ‖x‖^4 ≤ ‖x‖^5 := pow_le_pow_right₀ (by linarith) (by decide)
    rw [add_div]
    exact add_le_add_left ((div_le_div_of_nonneg_left hn (pow_pos hp 4) hv).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))) _
  · intro N x hr hx
    exact (coefficient_bound hb (hm.trans_le (h₂.trans hr)) (ht hr hx)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  intro N x hr hx
  refine (abs_sub_le _ (coefficient i j (mesh N) m (sample x)) _).trans
    ((add_le_add (hz hr hx.1) (stable hc (hm.trans_le (h₂.trans hr)) (hs hr hx.1) (ht hr hx.2))).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ChargeLimit.VectorLoop.MeshLimit

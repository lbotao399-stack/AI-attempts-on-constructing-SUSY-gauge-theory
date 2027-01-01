import ChargeLimit.OrbitPatch.Trace
import ChargeLimit.Bulk.Product

/-! Every article cutoff admits a fixed inner collar and an exponential distortion bound for the exact Wilson factor. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}

structure Room (c : SU2 → ℝ) where
  width : ℝ
  pos : 0 < width
  K : ℝ
  nonneg : 0 ≤ K
  compare : ∀ a b, chord a ≤ width → dist a b ≤ width →
    c a ≤ Real.exp (K * dist a b) * c b

theorem room (hc : IsCutoff c) : Nonempty (Room c) := by
  obtain ⟨d,l,hd,hl,h⟩ := Bulk.collar hc
  obtain ⟨K,hK,hk⟩ := lipschitz hc
  refine ⟨⟨d/2,half_pos hd,K/l,by positivity,?_⟩⟩
  intro a b ha hab
  have hh : chord b ≤ d := by
    rw [← id_dist] at ha ⊢
    linarith only [dist_triangle b a 1,dist_comm b a,ha,hab]
  have he := h b hh
  refine (hk a b).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (K/l*dist a b)) (hl.le.trans he)))
  rw [add_mul,one_mul,add_comm (_ * c b)]
  exact add_le_add le_rfl ((le_of_eq (show K * dist a b = K/l*dist a b*l from
    by field_simp)).trans (mul_le_mul_of_nonneg_left he (by positivity)))

lemma Room.atom (A : Room c) (hc : IsCutoff c) (hb : 0 ≤ β) (ha : chord a ≤ A.width)
    (hd : dist a b ≤ r) (hr : r ≤ A.width) :
    Bulk.atom β c a ≤ Real.exp ((β+A.K)*r) * Bulk.atom β c b := by
  have he : -β*energy a + A.K*dist a b ≤ (β+A.K)*r + -β*energy b := by
    linarith only [mul_le_mul_of_nonneg_left ((energy_le a b).trans
      (add_le_add le_rfl hd)) hb,mul_le_mul_of_nonneg_left hd A.nonneg]
  rw [Bulk.atom,Bulk.atom]
  refine (mul_le_mul_of_nonneg_left (A.compare _ _ ha (hd.trans hr)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (hc.nonneg _)

end ChargeLimit.OrbitPatch

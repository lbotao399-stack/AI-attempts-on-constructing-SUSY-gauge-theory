import ChargeLimit.CoordinateDistance

/-! A single comparison constant on the closed chart controls full squared chord distances in all volumes. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

def atLink (X : Field N) (e : Edge (N*2)) : Vec := fun a => X (e,a)

lemma atLink_le (X : Field N) (e : Edge (N*2)) : ‖atLink X e‖ ≤ ‖X‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => norm_le_pi_norm X (e,a)

lemma sq_links (X : Field N) :
    sq X = ∑ d : Fin 4, ∑ x : Paper.Lattice (N*2), ∑ a, (atLink X (x,d) a)^2 := by
  rw [sq,Fintype.sum_prod_type]
  simp only [Edge,Fintype.sum_prod_type,atLink]
  rw [Finset.sum_comm]

structure Control (L : Bounds c) where
  coarse : Patch L.margin
  fine : Patch L.radius
  D : ℝ
  pos : 0 < D
  compare : ∀ u v : Vec, ‖u‖ ≤ L.radius → ‖v‖ ≤ L.radius →
    ‖(link u).val - (link v).val‖ ≤ D * ‖u-v‖

theorem control (L : Bounds c) : Nonempty (Control L) := by
  obtain ⟨P⟩ := patch L.margin_pos
  obtain ⟨Q⟩ := patch L.pos
  obtain ⟨D,hd,h⟩ := bounded L.radius
  exact ⟨⟨P,Q,D,hd,h⟩⟩

variable {L : Bounds c} (T : Control L) {X Y : Field N}

lemma Control.distance_le (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius) :
    distance (field X) (field Y) ≤ T.D^2 * sq (X-Y) := by
  rw [distance,sq_links,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have he := T.compare _ _ ((atLink_le X (x,d)).trans hx) ((atLink_le Y (x,d)).trans hy)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (vector_sq _) (sq_nonneg _)

lemma distance_nonneg (U V : GaugeField N) : 0 ≤ distance U V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma distance_zero {U V : GaugeField N} (h : distance U V ≤ 0) : U = V := by
  by_contra he
  obtain ⟨⟨x,d⟩,hx⟩ := Function.ne_iff.mp he
  have hn : (U (x,d)).val ≠ (V (x,d)).val := fun e => hx (Subtype.ext e)
  have hk : 0 < distance U V := by
    unfold distance
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨d,Finset.mem_univ _,?_⟩
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨x,Finset.mem_univ _,?_⟩
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2
  exact hk.not_ge h

end Coordinates

end ChargeLimit.Chart

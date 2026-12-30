import Recon.Proof.RankOnePath
import Recon.Proof.RankOneTrack

/-! # `RankOne`: the operators of `rr α * aa q * rr β` and of `aa r * rr φ * aa s` have a quotient that does not depend on `φ` -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Matrix GoT LatticeDag LatticeDag.FieldNodes

namespace Recon

open Rank in
theorem rankOne : RankOne := by
  intro H _ _ _ R B S hS r s φ hr hs h0 hπ
  obtain ⟨α, q, β, a0, q0, b0, h⟩ := path r s hr hs
  have m0 : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have m : φ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], hπ⟩
  refine ⟨α φ, q φ, β φ, (h φ m).1, (h φ m).2.2.2.2, congrFun ?_⟩
  refine Continuous.ext_on hS.dense ?_ ?_ ?_
  · exact (B.u r).continuous.comp ((R.u φ).continuous.comp (B.u s).continuous)
  · exact (R.u _).continuous.comp ((B.u _).continuous.comp (R.u _).continuous)
  rintro _ ⟨p, hp, rfl⟩
  let U : ℝ → H := fun t => R.u (-β t) (B.u (-q t) (R.u (-α t) (B.u r (R.u t (B.u s (p 0))))))
  have d : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt U 0 x := fun x hx => by
    obtain ⟨-, da, dq, db, -⟩ := h x hx
    have k := (track_R hS db.neg).mul ((track_B hS dq.neg).mul ((track_R hS da.neg).mul
      ((track_B hS (differentiableAt_const r)).mul ((track_R hS differentiableAt_id).mul (track_B hS (differentiableAt_const s))))))
    refine k.still ?_ hp
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have e := (h t ht).2.2.2.2
    simp only [id, ← rr_inv, ← aa_inv]
    rw [← mul_assoc (aa r), e]
    group
  have e : U φ = U 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv) m m0
  have e0 : U 0 = p 0 := by
    simp only [U, a0, q0, b0, neg_zero, FD.zero]
    rw [← B.add r s, FD.neg_u]
  rw [e0] at e
  change _ = R.u (α φ) (B.u (q φ) (R.u (β φ) (p 0)))
  conv_rhs => rw [← e]
  simp only [U, FD.u_neg]

example : RankOne := rankOne

end Recon

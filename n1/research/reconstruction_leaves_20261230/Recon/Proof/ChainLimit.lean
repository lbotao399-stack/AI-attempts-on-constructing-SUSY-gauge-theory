import Recon.Stmt.Tube

/-! # The node `ChainLimit`, from `Damping`

Induction on the number of fields, for all powers of the energy at once. -/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon

/-- **The node `ChainLimit`**, from `Damping`. -/
theorem chainLimit_of (hD : Damping) : ChainLimit := by
  intro T hT β κ hβ hκ n
  obtain ⟨b, lim⟩ := hD T.H T.U hT.spectrum β κ hβ hκ
  induction n with
  | zero =>
    intro V h k
    simp only [chain, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    exact tendsto_const_nhds
  | succ n ih =>
    intro V h k
    obtain ⟨N, hN⟩ := hT.laws.field_bound (V 0)
    obtain ⟨C, s, hC⟩ := hN k
    set X : T.U.smooth := (List.ofFn fun j : Fin (n + 1) => T.field (V j.succ) (h j.succ)).prod T.Ω with hX
    let c : ℝ → T.U.smooth := fun ε => chain T n (fun j => V j.succ) (fun j => h j.succ) fun _ => κ ε
    have i : Tendsto (fun ε => (T.U.energy (k + N) (c ε) : T.H)) (𝓝[>] 0) (𝓝 (T.U.energy (k + N) X : T.H)) :=
      ih (fun j => V j.succ) (fun j => h j.succ) (k + N)
    -- the damped shorter chain in the norm `k + N`
    have e : Tendsto (fun ε => ‖(T.U.energy (k + N) (Energy.act T.U (κ ε) (c ε) - X) : T.H)‖) (𝓝[>] 0) (𝓝 0) := by
      have z := ((tendsto_iff_norm_sub_tendsto_zero.mp i).add (tendsto_iff_norm_sub_tendsto_zero.mp (lim (T.U.energy (k + N) X))))
      rw [add_zero] at z
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have q : (T.U.energy (k + N) (Energy.act T.U (κ ε) (c ε) - X) : T.H) =
          Band.smear T.U (κ ε) ((T.U.energy (k + N) (c ε) : T.H) - T.U.energy (k + N) X) +
            (Band.smear T.U (κ ε) (T.U.energy (k + N) X) - T.U.energy (k + N) X) := by
        rw [map_sub, Energy.energy_act, map_sub, sub_add_sub_cancel]; rfl
      rw [q]
      exact (norm_add_le _ _).trans (add_le_add_right (b ε hε _) _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z := e.const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) (h 0))
    rw [mul_zero] at z
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) z
    refine le_trans (le_of_eq ?_) (hC (h 0) (Energy.act T.U (κ ε) (c ε) - X))
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, map_sub, map_sub]
    rfl

example (hD : Damping) : ChainLimit := chainLimit_of hD

end Recon

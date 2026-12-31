import TargetReconstruction.Reconstruction.Nodes
import LatticeGap.Checks.Tube
import Recon.Proof.CommonShift
import Recon.Proof.Rotations

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex GoT LatticeGap
open scoped Topology InnerProductSpace
noncomputable section

variable {k : ℕ} {T : GoT.Theory} {v : Fin k → T.L} {F : (Fin k → Fin 4 → ℂ) → ℂ}

/-- A common translation leaves all successive differences unchanged. -/
private theorem add_mem_tube {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) (a : Fin 4 → ℂ) :
    (fun j => z j + a) ∈ tube k := by
  intro i j ij
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  exact hz i j ij

/-- Translating every test function preserves the vacuum expectation of their word. -/
private theorem word_shift (hT : Fields T) (a : E4) (v : Fin k → T.L) (h : Fin k → GoT.Test) :
    ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (v j)
      (SchwartzMap.compSubConstCLM ℂ a (h j))).prod T.Ω : T.H)⟫_ℂ =
    ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (v j) (h j)).prod T.Ω : T.H)⟫_ℂ := by
  have o : (⟨T.U.trans a T.Ω, PoincareRep.trans_mem T.Ω.2 a⟩ : T.U.smooth) = T.Ω :=
    Subtype.ext (hT.vacuum_trans a)
  have q := Recon.trans_prod (T := T) ⟨hT.field_bound, hT.field_star, hT.field_trans⟩ a v h T.Ω
  rw [o] at q
  rw [← q]
  nth_rewrite 1 [← hT.vacuum_trans a]
  exact (T.U.trans a).inner_map_map _ _

/-- A common real translation gives a continuation with the same boundary values. -/
private theorem continues_shift (hT : Fields T) (hF : LatticeGap.Continues T v F) (a : E4) :
    LatticeGap.Continues T v (fun z => F fun j => z j + fun μ => (a μ : ℂ)) := by
  refine ⟨hF.1.comp (f := fun z j => z j + fun μ => (a μ : ℂ))
    (by fun_prop) (fun z hz => add_mem_tube hz _), fun h hh => ?_⟩
  have lim := hF.2 (fun j => SchwartzMap.compSubConstCLM ℂ a (h j)) fun j =>
    (hh j).comp_homeomorph (Homeomorph.subRight a)
  rw [word_shift hT] at lim
  refine lim.congr fun ε => ?_
  rw [← integral_add_right_eq_self _ (fun _ : Fin k => a)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]
  congr 2
  funext j μ
  simp only [PiLp.add_apply, Pi.add_apply, ofReal_add, add_right_comm]

/-- Invariance under real translations extends along each complex line of common translations. -/
theorem tubeShift : TubeShift := by
  intro T hT _ k v F hF z hz a
  let p : Fin k → Fin 4 → ℂ := fun j μ => z j μ + (a μ).re
  let q : Fin k → Fin 4 → ℂ := fun _ μ => (a μ).im
  have hp : p ∈ tube k := add_mem_tube hz (fun μ => (a μ).re)
  have e : p + I • q = fun j => z j + a := by
    funext j μ
    simp only [p, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc, mul_comm I, re_add_im]
  have hc : p + I • q ∈ tube k := e.symm ▸ add_mem_tube hz a
  have line := Recon.Plane.on_line tube_open tube_convex
    (hF.1.sub (differentiableOn_const (F z))) p q hp I hc (by
      refine Eventually.of_forall fun t => sub_eq_zero.mpr ?_
      let b : E4 := WithLp.toLp 2 fun μ => (a μ).re + t * (a μ).im
      have eq : p + (t : ℂ) • q = fun j => z j + fun μ => (b μ : ℂ) := by
        funext j μ
        simp [p, q, b, add_assoc]
      rw [eq]
      exact continues_unique (continues_shift hT hF b) hF hz)
  rw [e] at line
  exact sub_eq_zero.mp line

end
end TargetReconstruction.Donor

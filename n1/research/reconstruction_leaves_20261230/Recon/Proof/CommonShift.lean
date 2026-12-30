import Recon.Stmt.Tube
import SchwartzKernel.Kernel

/-! # The node `CommonShift`

For products of test functions this is `field_trans` and `vacuum_trans`. Products are total (`SchwartzKernel.products_dense`). -/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

/-- A translation moves through a product of fields. -/
theorem trans_prod {T : Theory} (hT : FieldLaws T) (a : E4) : ∀ {k : ℕ} (V : Fin k → T.L) (f : Fin k → Test) (v : T.U.smooth),
    T.U.trans a ((List.ofFn fun j => T.field (V j) (f j)).prod v : T.H) =
      ((List.ofFn fun j => T.field (V j) (SchwartzMap.compSubConstCLM ℂ a (f j))).prod
        ⟨T.U.trans a v, PoincareRep.trans_mem v.2 a⟩ : T.H)
  | 0, _, _, _ => by simp
  | k + 1, V, f, v => by
    simp only [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    rw [hT.field_trans (V 0) a (f 0) (SchwartzMap.compSubConstCLM ℂ a (f 0)) (fun x => by simp)]
    congr 2
    exact Subtype.ext (trans_prod hT a (fun j => V j.succ) (fun j => f j.succ) v)

/-- **The node `CommonShift`.** -/
theorem commonShift : CommonShift := by
  intro T hT k V Φ hΦ a P
  let w : 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ (T.Ω : T.H)).comp Φ
  have e : w.comp (tr fun _ => a) = w := by
    refine ContinuousLinearMap.ext_on (SchwartzKernel.products_dense E4 k) ?_
    rintro Q ⟨f, -, hQ⟩
    change ⟪(T.Ω : T.H), Φ (tr (fun _ => a) Q)⟫_ℂ = ⟪(T.Ω : T.H), Φ Q⟫_ℂ
    rw [hΦ f Q hQ, hΦ (fun j => SchwartzMap.compSubConstCLM ℂ a (f j)) (tr (fun _ => a) Q) fun x => by simp [hQ]]
    have o : (⟨T.U.trans a T.Ω, PoincareRep.trans_mem T.Ω.2 a⟩ : T.U.smooth) = T.Ω := Subtype.ext (hT.vacuum_trans a)
    have q := trans_prod hT.laws a V f T.Ω
    rw [o] at q
    rw [← q]
    nth_rewrite 1 [← hT.vacuum_trans a]
    exact (T.U.trans a).inner_map_map _ _
  exact DFunLike.congr_fun e P

example : CommonShift := commonShift

end Recon

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
namespace XuGap
noncomputable section
variable {R:Type} [NormedRing R] [NormOneClass R]
/-- Fixed actual ordered graph polynomial product envelope. -/
theorem actualOriginalShortNoiseProductNorm (L:List R) (W:ℝ) (hW:0≤W)
    (h:∀ a∈L,‖a‖≤W):‖L.prod‖≤W^L.length:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
      have ha:=h a (List.mem_cons_self)
      have hL:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
      simp only [List.prod_cons,List.length_cons,pow_succ]
      calc
        _≤‖a‖*‖L.prod‖:=norm_mul_le _ _
        _≤W*W^L.length:=mul_le_mul ha hL (norm_nonneg _) hW
        _=_:=mul_comm _ _
/-- Literal ordered product replacement at the SAME physical noise
and tag realization. Each actual factor and flat factor shares
the same polynomial noise envelope W. One weak error changes one
actual slot; arbitrary repeated labels and original noncommuting
slot order are retained. -/
theorem actualOriginalShortNoiseProductDifference (L:List (R×R))
    (W δ:ℝ) (hW:0≤W) (hδ:0≤δ)
    (h:∀ a∈L,‖a.1‖≤W ∧ ‖a.2‖≤W ∧ ‖a.1-a.2‖≤δ*W):
    ‖(L.map Prod.fst).prod-(L.map Prod.snd).prod‖≤δ*L.length*W^L.length:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
      have ha:=h a (List.mem_cons_self)
      have hL:∀ b∈L,‖b.1‖≤W ∧ ‖b.2‖≤W ∧ ‖b.1-b.2‖≤δ*W:=
        fun b hb=>h b (List.mem_cons_of_mem _ hb)
      have hP:=actualOriginalShortNoiseProductNorm (L.map Prod.fst) W hW (fun b hb=>by
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hb
        exact (hL x hx).1)
      simp only [List.length_map] at hP
      have hDiff:=ih hL
      let x:=(L.map Prod.fst).prod
      let y:=(L.map Prod.snd).prod
      change ‖a.1*x-a.2*y‖≤δ*(L.length+1:ℕ)*W^(L.length+1)
      rw [show a.1*x-a.2*y=(a.1-a.2)*x+a.2*(x-y) by noncomm_ring]
      have h1:‖(a.1-a.2)*x‖≤(δ*W)*W^L.length:=
        (norm_mul_le _ _).trans (mul_le_mul ha.2.2 hP (norm_nonneg _) (mul_nonneg hδ hW))
      have h2:‖a.2*(x-y)‖≤W*(δ*L.length*W^L.length):=
        (norm_mul_le _ _).trans (mul_le_mul ha.2.1 hDiff (norm_nonneg _) hW)
      exact (norm_add_le _ _).trans (by nlinarith [h1,h2,show δ*(L.length+1:ℕ)*W^(L.length+1)=(δ*W)*W^L.length+W*(δ*L.length*W^L.length) by push_cast;rw [pow_succ];ring])
#print axioms actualOriginalShortNoiseProductNorm
#print axioms actualOriginalShortNoiseProductDifference
end
end XuGap

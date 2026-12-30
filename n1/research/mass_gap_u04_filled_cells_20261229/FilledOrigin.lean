import XuGap.FilledWalls
import XuGap.FilledLeafCount

/-!
# Offset codes attached to lifted cells

The point used to localize a source may lie in any translate by a
period. It is the cell of the source that is encoded, with its
group number and subset. The origin z is arbitrary.
-/

noncomputable section
open LatticeDag.BoundsSplit
namespace XuGap.Filled

variable {J : Type} {R n g p : ℕ} {ℓ δ : ℝ}

theorem arbitrary_origin (z : Fin 4 → ℝ)
    (j : J → Fin 4 → ℤ) (a : J → Fin g) (b : J → Finset (Fin p))
    (hl : 0 < ℓ) (hd : 0 ≤ δ)
    (h : ∀ i, ∃ x ∈ cell ℓ δ (j i), ∀ μ, |x μ - z μ| ≤ ℓ * (R*(1+n):ℕ))
    (hi : Function.Injective fun i => (j i,a i,b i)) :
    Nonempty (J ↪ BoxCode (width R) g p n) := by
  let lo := fun μ => start R n ℓ (z μ)
  have h0 (i : J) (μ : Fin 4) :
      lo μ ≤ j i μ ∧ j i μ < lo μ + ↑(width R * (1+n)) := by
    obtain ⟨x,hc,hz⟩ := h i
    obtain ⟨hu,hv⟩ := hc μ
    exact within hl (by linarith) (by linarith) (hz μ)
  let code : J → Fin 4 → Fin (width R * (1+n)) := fun i μ =>
    ⟨(j i μ - lo μ).toNat, encode (h0 i μ)⟩
  refine ⟨⟨fun i => (code i,a i,b i), ?_⟩⟩
  intro u v he
  have hc : code u = code v := congrArg Prod.fst he
  have ht : (a u,b u) = (a v,b v) := congrArg Prod.snd he
  have hj : j u = j v := by
    funext μ
    have ht' : (j u μ - lo μ).toNat = (j v μ - lo μ).toNat :=
      congrArg Fin.val (congrFun hc μ)
    have hu := (h0 u μ).1
    have hv := (h0 v μ).1
    omega
  apply hi
  exact Prod.ext hj ht

#print axioms XuGap.Filled.arbitrary_origin

end XuGap.Filled

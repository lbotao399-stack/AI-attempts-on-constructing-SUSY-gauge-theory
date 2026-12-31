import ChargeLimit.OneFieldRational

/-! Four comparisons for one letter already force the Pauli inequalities. The vectors need not have limits. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Frames Spectral Realization

lemma limiting_spin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S Q : ℕ → Fin 2 → H) {a : Fin 4 → ℂ}
    (h : ∀ i j, Tendsto (fun r => ⟪S r i,S r j⟫_ℂ + ⟪Q r j,Q r i⟫_ℂ) atTop
        (𝓝 (2 * ∑ μ, sigma μ i j * a μ))) (s : Fin 2 → ℂ) :
    0 ≤ (∑ μ, spin s μ * a μ).re := by
  have he : Tendsto (fun r => contract (star s) s
        (Matrix.of fun i j => ⟪S r i,S r j⟫_ℂ + ⟪Q r j,Q r i⟫_ℂ)) atTop
      (𝓝 (contract (star s) s (Matrix.of fun i j => 2 * ∑ μ, sigma μ i j * a μ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h i j).const_mul (star (s i) * s j)
  rw [expand_spin,two_mul] at he
  have hn := (Complex.continuous_re.tendsto _).comp he
  rw [Complex.add_re] at hn
  apply (show ∀ r : ℝ, 0 ≤ r + r → 0 ≤ r by intro r hr; linarith)
  apply ge_of_tendsto hn
  refine Eventually.of_forall fun r => ?_
  simp only [Function.comp_apply,← contract_forms,Complex.add_re,Pi.star_apply,star_star]
  have hp (v : H) : 0 ≤ (⟪v,v⟫_ℂ).re :=
    (sq_nonneg ‖v‖).trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) v).symm
  exact add_nonneg (hp _) (hp _)

theorem Approx.energy (hl : LocalMoments m) (h : Approx B m) : Inequalities B m := by
  classical
  obtain ⟨T,W,_,he⟩ := model hl
  rw [← he] at h ⊢
  intro d g hg s
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hg
  let f : ↥(B.atRadius n) := ⟨g,hn⟩
  let q : Fin 2 × Fin 2 → Clause B := fun p => some (.inr ⟨n,f,d,p⟩)
  obtain ⟨x,hx⟩ := h.sequence (Finset.univ.image q) (Finset.card_image_le.trans (by decide))
  let V := kinBase W
  apply limiting_spin (fun r i => evaluation V (actR (x r 0) (x r 1) i n d g))
    (fun r i => evaluation V (actL (x r 0) (x r 1) i n d g)) (a:=vector _ d g) _ s
  intro i j
  simp only [pairing]
  have hp := hx (q (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  dsimp only [q,atFit,read,comparison,f] at hp
  simpa only [one_mul,sub_add_cancel,zero_add] using
    hp.add_const (2 * ∑ μ, sigma μ i j * vector (vacuumNumber V) d g μ)

end ChargeLimit.OneField

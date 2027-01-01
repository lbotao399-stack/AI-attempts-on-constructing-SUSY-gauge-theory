import SectorGap.UVBox
import SectorGap.UVForm

/-!
# Mixed-word estimates and joint almost-everywhere convergence

The complex residual of a sector Gram entry is a vacuum reading of the
same compact combination in every sector. The test is a scalar inequality
on the mixture before any disintegration.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors

namespace SectorGap.UV

variable {T : Theory} {D : Decomposition T} {m : ℕ}

/-- An ordered pair of fields, centred at the proposed two-point limit. -/
def pair (W V : T.L) (h : Fin m → Test) (c : ℂ) : Combo T :=
  (∑ b, op (T.star W) (Deriv.cj (h b)) (op V (h b) (oneWord T))) - c • oneWord T

theorem pair_mem (W V : T.L) {h : Fin m → Test} (hc : ∀ b, HasCompactSupport (h b))
    (c : ℂ) : pair (T := T) W V h c ∈ cpt T := by
  unfold pair
  refine (cpt T).sub_mem ((cpt T).sum_mem fun b _ => ?_) ((cpt T).smul_mem c (oneWord_mem T))
  have hstar : HasCompactSupport (Deriv.cj (h b)) :=
    (hc b).comp_left (g := conj) (map_zero _)
  exact op_mem (V := T.star W) hstar (op_mem (V := V) (hc b) (oneWord_mem T))

theorem pair_read {F : Sector T} (hf : Fields F.theory) (W V : T.L)
    (h : Fin m → Test) (c : ℂ) :
    reading F (pair W V h c) =
      (∑ b, ⟪(F.field W (h b) F.Ω : F.H), (F.field V (h b) F.Ω : F.H)⟫_ℂ) - c := by
  have id (b) : ⟪(F.Ω : F.H),
      (F.field (T.star W) (Deriv.cj (h b)) (F.field V (h b) F.Ω) : F.H)⟫_ℂ =
      ⟪(F.field W (h b) F.Ω : F.H), (F.field V (h b) F.Ω : F.H)⟫_ℂ := by
    have e := hf.field_star W (h b) (Deriv.cj (h b)) (fun _ => rfl)
      F.Ω (F.field V (h b) F.Ω)
    rw [← inner_conj_symm, ← inner_conj_symm (F.field W (h b) F.Ω : F.H)]
    exact congrArg (starRingEnd ℂ) e.symm
  have n : ‖(F.Ω : F.H)‖ = 1 := hf.vacuum_norm
  simp only [reading, pair, map_sub, map_sum, map_smul, vec_op, oneWord_vec,
    Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, inner_sub_right, inner_sum,
    inner_smul_right, id, inner_self_eq_norm_sq_to_K, n]
  simp

/-- The estimate is on the whole space. No choice of a sector or of
an exceptional set enters the construction of the finite translation rules. -/
theorem extract {ι : Type} [Fintype ι] (hT : Fields T) (hD : Decomposes D)
    {X : ℕ → ι → Combo T} (hc : ∀ q i, X q i ∈ cpt T)
    {Y : ℕ → ι → D.Λ → ℂ} {c : ι → ℂ}
    (e : ∀ q i, ∀ᵐ a ∂D.μ, reading (D.F a) (X q i) = Y q i a - c i)
    (B : ℕ → ι → Rule) (lim : Tendsto (fun q => ∑ i, price (B q i) (X q i)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ a ∂D.μ, ∀ i,
      Tendsto (fun k => Y (p k) i a) atTop (𝓝 (c i)) := by
  have h (q i) : Integrable (fun a => ‖Y q i a - c i‖ ^ 2) D.μ ∧
      (∫ a, ‖Y q i a - c i‖ ^ 2 ∂D.μ) ≤ price (B q i) (X q i) := by
    obtain ⟨u, v⟩ := estimate hT hD (B q i) (hc q i)
    have r : (fun a => ‖reading (D.F a) (X q i)‖ ^ 2) =ᵐ[D.μ]
        (fun a => ‖Y q i a - c i‖ ^ 2) :=
      (e q i).mono fun _ f => by simp only [f]
    exact ⟨u.congr r, (integral_congr_ae r.symm).trans_le v⟩
  apply choose (fun q => integrable_finset_sum _ fun i _ => (h q i).1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro q
  dsimp only
  rw [integral_finset_sum _ fun i _ => (h q i).1]
  exact Finset.sum_le_sum fun i _ => (h q i).2

end SectorGap.UV
#print axioms SectorGap.UV.pair_read
#print axioms SectorGap.UV.extract

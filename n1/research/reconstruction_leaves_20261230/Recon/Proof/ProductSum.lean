import Recon.Proof.ProductTerms
/-! `fl` as a sum of letters times contractions. -/
noncomputable section
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Recon.Free
namespace Recon.FreeP
section gen
variable {U W ι : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [Fintype ι]
/-- An even derivation whose values are sums of (number) times (letter) is a sum of (letter) times (contraction). -/
theorem der_sum (h₀ : U →ₗ[ℂ] U) (h₁ : W →ₗ[ℂ] W) (hk : Ok 1 (ev ∘ₗ h₀ : U →ₗ[ℂ] Sup U W) (od ∘ₗ h₁)) (v : ι → U) (a : ι → U →ₗ[ℂ] ℂ) (w : ι → W) (b : ι → W →ₗ[ℂ] ℂ)
    (e₀ : ∀ u, h₀ u = ∑ i, a i u • v i) (e₁ : ∀ u, h₁ u = ∑ i, b i u • w i) (x : Sup U W) :
    der hk x = ∑ i, (ev (v i) * annE (a i) x + od (w i) * annO (b i) x) := by
  refine indl (C := fun x => der hk x = ∑ i, (ev (v i) * annE (a i) x + od (w i) * annO (b i) x)) ?_ ?_ ?_ ?_ ?_ x
  · intro r; simp [der_one]
  · intro r x h; simp only [map_smul, h, Finset.smul_sum, smul_add, mul_smul_comm]
  · intro l x h
    have e (i) (y : Sup U W) : ev l * (ev (v i) * y) = ev (v i) * (ev l * y) := by rw [← mul_assoc, ← mul_assoc, ev_ev]
    have e' (i) (y : Sup U W) : ev l * (od (w i) * y) = od (w i) * (ev l * y) := by rw [← mul_assoc, ← mul_assoc, ev_od]
    rw [der_ev, h, LinearMap.comp_apply, e₀, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [annE_ev, annO_ev, mul_add, mul_add, e, e', map_smul, smul_mul_assoc, mul_smul_comm]; abel
  · intro l x h
    have e (i) (y : Sup U W) : od l * (ev (v i) * y) = ev (v i) * (od l * y) := by rw [← mul_assoc, ← mul_assoc, ev_od]
    have e' (i) (y : Sup U W) : od l * (od (w i) * y) = -(od (w i) * (od l * y)) := by rw [← mul_assoc, ← mul_assoc, od_od, neg_mul]
    rw [der_od, h, one_smul, LinearMap.comp_apply, e₁, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [annE_od, annO_od, mul_add, mul_add, e, e', map_smul, smul_mul_assoc, mul_smul_comm, mul_neg]; abel
  · intro x y h h'
    simp only [map_add, h, h', mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by abel
end gen

theorem ct_neg (u p) : ct u (-p) = -ct u p := LinearMap.ext fun q => by
  change prop u (-p * FreeModel.flip q) = -prop u (p * FreeModel.flip q); rw [neg_mul, map_neg]
/-- The derivation `fl` as a sum over the colours. -/
theorem fl_eq (α n u) (x : Alg) : fl α n u x = ∑ i : Fin 3 × Fin 2,
    (ev (Pi.single i.1 (0, ![t0 n u * (μ 0 * μb 1 ^ 3), -(t0 n u * (μ 1 * μb 1 ^ 3))] i.2)) * annE (aF u i.1 (![μ α * μ 1, μ α * μ 0] i.2)) x +
     od (Pi.single i.1 (![t0 n u * μ 0, -(t0 n u * μ 1)] i.2, 0)) * annO (aL u i.1 (![μ α * (μ 1 * μb 1 ^ 3), μ α * (μ 0 * μb 1 ^ 3)] i.2)) x) := by
  unfold fl
  refine der_sum _ _ _ (fun i : Fin 3 × Fin 2 => _) (fun i => _) (fun i => _) (fun i => _) (fun l => ?_) (fun l => ?_) x
  · funext c
    rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single c (fun b _ h => ?_) (fun h => absurd (Finset.mem_univ c) h)]
    · rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; beta_reduce; rw [Pi.single_eq_same, Pi.single_eq_same]
      refine Prod.ext ?_ ?_
      · change (0 : Spin) = (_ : ℂ) • (0 : Spin) + (_ : ℂ) • (0 : Spin); rw [smul_zero, smul_zero, add_zero]
      · change ct u (μ α * μ 1) (l c).2 • (t0 n u * (μ 0 * μb 1 ^ 3)) - ct u (μ α * μ 0) (l c).2 • (t0 n u * (μ 1 * μb 1 ^ 3)) =
          ct u (μ α * μ 1) (l c).2 • (t0 n u * (μ 0 * μb 1 ^ 3)) + ct u (μ α * μ 0) (l c).2 • -(t0 n u * (μ 1 * μb 1 ^ 3))
        rw [smul_neg, sub_eq_add_neg]
    · rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; beta_reduce; rw [Pi.single_eq_of_ne h.symm, Pi.single_eq_of_ne h.symm, smul_zero, smul_zero, add_zero]
  · funext c
    rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single c (fun b _ h => ?_) (fun h => absurd (Finset.mem_univ c) h)]
    · rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; beta_reduce; rw [Pi.single_eq_same, Pi.single_eq_same]
      refine Prod.ext ?_ ?_
      · change ct u (μ α * (μ 1 * μb 1 ^ 3)) (l c).1 • (t0 n u * μ 0) - ct u (μ α * (μ 0 * μb 1 ^ 3)) (l c).1 • (t0 n u * μ 1) =
          ct u (μ α * (μ 1 * μb 1 ^ 3)) (l c).1 • (t0 n u * μ 0) + ct u (μ α * (μ 0 * μb 1 ^ 3)) (l c).1 • -(t0 n u * μ 1)
        rw [smul_neg, sub_eq_add_neg]
      · change (0 : Spin) = (_ : ℂ) • (0 : Spin) + (_ : ℂ) • (0 : Spin); rw [smul_zero, smul_zero, add_zero]
    · rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; beta_reduce; rw [Pi.single_eq_of_ne h.symm, Pi.single_eq_of_ne h.symm, smul_zero, smul_zero, add_zero]
theorem Fbar_neg (c p) : (ev (Pi.single c (0, -p)) : Alg) = -Fbar c p := by
  rw [Fbar, ← map_neg, ← Pi.single_neg, Prod.neg_mk, neg_zero]
theorem lam_neg (c p) : (od (Pi.single c (-p, 0)) : Alg) = -lam c p := by
  rw [lam, ← map_neg, ← Pi.single_neg, Prod.neg_mk, neg_zero]
end Recon.FreeP

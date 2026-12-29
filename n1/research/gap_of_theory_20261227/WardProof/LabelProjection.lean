import WardLib.UnitaryMean
import WardLib.Spread
import GoT.Stmt.RotationCovariance
import WardDag.UnitaryDense
import WardDag.LabelProjection

noncomputable section
open Complex Matrix
namespace GoT
open WardLib WardLib.UnitaryMean WardProof.Spread in
theorem WardProof.LabelProjection (RC : Stmt.RotationCovariance) (D : Ward.UnitaryDense) :
    Ward.LabelProjection := fun T h S fin hS hs => by
  -- A linear projection onto `S` that is zero on static labels.
  obtain ⟨σ, hσ⟩ := LinearMap.exists_leftInverse_of_injective ((St T).mkQ ∘ₗ S.subtype) (by
    refine LinearMap.ker_eq_bot'.mpr fun V hV => Subtype.ext (hs _ V.2 (mem_St.mp ?_))
    exact (Submodule.Quotient.mk_eq_zero _).mp hV)
  let π : T.L →ₗ[ℂ] S := σ ∘ₗ (St T).mkQ
  have πv (V) (hV : V ∈ S) : (π V : T.L) = V := congrArg Subtype.val (LinearMap.congr_fun hσ ⟨V, hV⟩)
  have πs (V) (hV : T.Static V) : π V = 0 := by
    change σ ((St T).mkQ V) = 0
    rw [show (St T).mkQ V = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (mem_St.mpr hV), map_zero]
  -- `S` lies in one space of bounded dimension.
  obtain ⟨n, hn⟩ : ∃ n, S ≤ T.dim n := by
    obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional S).mpr fin
    choose n hn using h.dim_top
    exact ⟨s.sup n, Submodule.span_le.mpr fun V hV => h.dim_mono (Finset.le_sup (f := n) hV) (hn V)⟩
  obtain ⟨p, hp, -⟩ := average h (fun V g => T.rot g (π (T.rot g⁻¹ V) : T.L))
    (fun V W g => by simp only [map_add, Submodule.coe_add]) (fun c V g => by simp only [map_smul, Submodule.coe_smul])
    (fun V => ⟨n, fun g => h.rot_dim _ _ _ (hn (π _).2)⟩) (fun V ℓ => by
      obtain ⟨k, hk⟩ := h.dim_top V
      obtain ⟨d, b, c, hb, hc⟩ := coords h k
      have e (g) : ℓ (T.rot g (π (T.rot g⁻¹ V) : T.L)) = ∑ i, c i (T.rot g⁻¹ V) * ℓ (T.rot g (π (b i) : T.L)) := by
        conv_lhs => rw [hc _ (h.rot_dim g⁻¹ k V hk)]
        simp only [map_sum, map_smul, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul]
      simp only [e]
      exact Pol.sum _ fun i => (rot_pol h V (c i)).inv.mul (rot_pol h _ ℓ))
  refine ⟨p, fun g V => dual_ext fun ℓ => ?_, fun V => ?_, fun V hV => dual_ext fun ℓ => ?_, fun V hV => dual_ext fun ℓ => ?_⟩
  · refine dense D (rot_pol h V (ℓ ∘ₗ p)) (rot_pol h (p V) ℓ) (fun g a b => ?_) g
    change ℓ (p (T.rot g V)) = (ℓ ∘ₗ T.rot g) (p V)
    rw [hp, hp, ← m_left _ g a b]
    simp only [LinearMap.comp_apply, ← rot_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
  · by_contra hV
    obtain ⟨ℓ, ne, z⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hV inferInstance
    refine ne ?_
    have e (g) : ℓ (T.rot g (π (T.rot g⁻¹ V) : T.L)) = 0 :=
      (Submodule.mem_bot ℂ).mp (z ▸ Submodule.mem_map_of_mem (hS g _ (π _).2))
    rw [hp]; simp only [e, m_const]
  · rw [hp]
    have e (g) : T.rot g (π (T.rot g⁻¹ V) : T.L) = V := by
      rw [πv _ (hS _ _ hV), ← rot_mul, mul_inv_cancel, map_one]; rfl
    simp only [e, m_const]
  · rw [hp]
    simp only [πs _ (static_rot RC h _ hV), Submodule.coe_zero, map_zero, m_const]
end GoT

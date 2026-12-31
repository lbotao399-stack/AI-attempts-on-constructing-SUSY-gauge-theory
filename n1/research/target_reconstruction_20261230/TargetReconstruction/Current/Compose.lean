import TargetReconstruction.Current.Flux
import TargetReconstruction.Current.Conserved
import TargetReconstruction.Cone.Assembly
import TargetReconstruction.Cone.UpperVacuum

/-!
# The stress tensor from the supercurrent: the composition of the six statements

The Ward identities of the four charges come from `Cone.all`, the flux of the lower part of the current from `rightUpperVacuum`.
-/

namespace TargetReconstruction.Current
open Matrix Complex MeasureTheory Filter Paper Cone Function
open Cone.Words Cone.Variation
open scoped Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ} {G : Points V}

theorem weight_ne (μ : Fin 4) : weight μ ≠ 0 := by unfold weight; split_ifs <;> simp

/-- The Pauli matrices are orthogonal. -/
theorem trace_sigma (μ ν : Fin 4) : ∑ α, ∑ β, sigma ν β α * sigma μ α β = if μ = ν then 2 else 0 := by
  have s0 : sigma 0 = pauli 0 := rfl
  have s1 : sigma 1 = pauli 1 := rfl
  have s2 : sigma 2 = pauli 2 := rfl
  have s3 : sigma 3 = 1 := rfl
  fin_cases μ <;> fin_cases ν <;> simp [s0, s1, s2, s3, pauli, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num

/-- Terms of the variation, with the weight of the current inside. -/
theorem tensor_sum (μ ν : Fin 4) : variationTensor o j δ z y μ ν = ∑ p : Fin 2 × Fin 2, (sigma ν p.2 p.1 / (8 * weight ν)) •
    ((1:ℂ) • (weight μ • o.adjointVariation (δ p.2) (currentOf j z y μ p.1)) + (1:ℂ) • (weight μ • δ p.1 (o.star (currentOf j z y μ p.2)))) := by
  unfold variationTensor
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [one_smul, one_smul, ← smul_add, smul_smul, smul_smul]
  congr 1
  ring

/-- The two orders of the variations add up to one derivative. -/
theorem derivative_sum (hal : ∀ α β v, IsNull G (δ α (o.adjointVariation (δ β) v) + o.adjointVariation (δ β) (δ α v) - (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v)) (ν : Fin 4) (v : V) :
    IsNull G (∑ p : Fin 2 × Fin 2, (sigma ν p.2 p.1 / (8 * weight ν)) • ((1:ℂ) • (δ p.1 (o.adjointVariation (δ p.2) v) + o.adjointVariation (δ p.2) (δ p.1 v)) +
      (1:ℂ) • (o.adjointVariation (δ p.2) (δ p.1 v) + δ p.1 (o.adjointVariation (δ p.2) v))) - d ν v) := by
  have e : ∀ α β, (nulls G).mkQ (δ α (o.adjointVariation (δ β) v)) + (nulls G).mkQ (o.adjointVariation (δ β) (δ α v)) = (2:ℂ) • ∑ μ, (sigma μ α β * weight μ) • (nulls G).mkQ (d μ v) := fun α β => by
    have h := (Submodule.Quotient.mk_eq_zero (nulls G)).2 (hal α β v)
    rw [← Submodule.mkQ_apply, map_sub, map_add, sub_eq_zero] at h
    rw [h]
    simp only [map_smul, map_sum, weight]
  refine mem_nulls.1 ((Submodule.Quotient.mk_eq_zero (nulls G)).1 ?_)
  rw [← Submodule.mkQ_apply, map_sub, sub_eq_zero]
  simp only [map_sum, map_smul, map_add, one_smul]
  have g : ∀ p : Fin 2 × Fin 2, (sigma ν p.2 p.1 / (8 * weight ν)) • ((nulls G).mkQ (δ p.1 (o.adjointVariation (δ p.2) v)) + (nulls G).mkQ (o.adjointVariation (δ p.2) (δ p.1 v)) +
      ((nulls G).mkQ (o.adjointVariation (δ p.2) (δ p.1 v)) + (nulls G).mkQ (δ p.1 (o.adjointVariation (δ p.2) v)))) =
      ∑ μ, (sigma ν p.2 p.1 * sigma μ p.1 p.2 * (weight μ / (2 * weight ν))) • (nulls G).mkQ (d μ v) := fun p => by
    rw [add_comm ((nulls G).mkQ (o.adjointVariation (δ p.2) (δ p.1 v))), e, ← two_smul ℂ, smul_smul, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_smul]
    congr 1
    have := weight_ne ν
    field_simp
    ring
  simp only [g]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.sum_mul, Fintype.sum_prod_type, trace_sigma]
  rw [Finset.sum_eq_single ν (fun μ _ h => by simp [h]) (by simp), if_pos rfl]
  have := weight_ne ν
  rw [show (2:ℂ) * (weight ν / (2 * weight ν)) = 1 by field_simp, one_smul]

/-- The adjoint current is conserved with the same weights. -/
theorem star_conserved (E : RightAngles o G) (hd : Derives G d) {J : Fin 4 → V} (h : IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (J μ))) :
    IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (o.star (J μ))) := by
  have a := (Submodule.Quotient.mk_eq_zero (nulls G)).2 (E.null_star _ h)
  refine mem_nulls.1 ((Submodule.Quotient.mk_eq_zero (nulls G)).1 (Eq.trans ?_ a))
  simp only [← Submodule.mkQ_apply, map_sum, map_smulₛₗ]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have b : (nulls G).mkQ (o.star (d μ (J μ))) = (nulls G).mkQ ((orient μ : ℂ) • d μ (o.star (J μ))) := (Submodule.Quotient.eq (nulls G)).2 (dStar E hd μ (J μ))
  rw [b, map_smul, smul_smul]
  congr 1
  by_cases h3 : μ = 3 <;> simp [h3, orient]

theorem stressFromCurrent_of (c1 : StarFlowsNode) (c2 : TwiceNode) (c3 : TensorNode) (c4 : CommuteNode) (c5 : CurlNode) (c6 : AdjointNode) : StressFromCurrent := by
  intro V _ _ o o' j d δ z y w G R S n E t l f c
  have hd : Derives G d := l.derivative
  have f' := rightUpperVacuum V o o' G j d δ _ z y w E t l f
  have F : ∀ α, Flows o G d (currentOf j z y · α) (δ α) := fun α => flows t l f'.flux α
  have L := fun α => (varNode V o G d _ _ E hd (F α)).1
  have L' := fun α => (varNode V o G d _ _ E hd (F α)).2
  have W := (Cone.all E t l f').2
  have odd' : ∀ μ α, IsNull G (o.par (o.star (currentOf j z y μ α)) + o.star (currentOf j z y μ α)) := fun μ α => by
    have h := Same.symm (starPar E (currentOf j z y μ α))
    rw [(F α).odd μ, map_neg] at h
    simpa [Same] using h
  -- the flux of the variation with the index of the current on the box
  have M : ∀ ν k (i : Fin k) (u : Fin k → V) x, Injective x → Lim G x u i (fun μ => variationTensor o j δ z y μ ν) (G k x (update u i (d ν (u i)))) := by
    intro ν k i u x hx
    let t : Fin 2 × Fin 2 → V := fun p => (1:ℂ) • (δ p.1 (o.adjointVariation (δ p.2) (u i)) + o.adjointVariation (δ p.2) (δ p.1 (u i))) + (1:ℂ) • (o.adjointVariation (δ p.2) (δ p.1 (u i)) + δ p.1 (o.adjointVariation (δ p.2) (u i)))
    have a : ∀ p : Fin 2 × Fin 2, Lim G x u i (fun μ => (1:ℂ) • (weight μ • o.adjointVariation (δ p.2) (currentOf j z y μ p.1)) + (1:ℂ) • (weight μ • δ p.1 (o.star (currentOf j z y μ p.2)))) ((G k x).toLinearMap u i (t p)) := fun p => by
      rw [map_add, map_smul, map_smul]
      refine Lim.lin E hx (lim_weight ?_) (lim_weight ?_) 1 1
      · exact c2 V o G d (currentOf j z y · p.1) (δ p.1) (o.adjointVariation (δ p.2)) E (fun μ => by rw [(F p.1).odd μ, neg_add_cancel]; exact (nulls G).zero_mem) (F p.1).flux (L' p.2)
          (fun v hv => W v hv _ ⟨p.2, .inr rfl⟩) k i u x hx
      · exact c2 V o G d (fun μ => o.star (currentOf j z y μ p.2)) (o.adjointVariation (δ p.2)) (δ p.1) E (fun μ => odd' μ p.2) (c1 V o G d _ _ E hd (F p.2)) (L p.1)
          (fun v hv => W v hv _ ⟨p.1, .inl rfl⟩) k i u x hx
    have b := Lim.sum E hx Finset.univ (fun p : Fin 2 × Fin 2 => sigma ν p.2 p.1 / (8 * weight ν)) a
    have e : ∑ p, sigma ν p.2 p.1 / (8 * weight ν) * (G k x).toLinearMap u i (t p) = (G k x).toLinearMap u i (∑ p, (sigma ν p.2 p.1 / (8 * weight ν)) • t p) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [e] at b
    simp only [← tensor_sum] at b
    rw [MultilinearMap.toLinearMap_apply, eqSlot (derivative_sum l.algebra ν (u i)) hx i u] at b
    exact b
  -- the other order of the indices differs by a curl
  let A : Fin 4 → Fin 4 → Fin 4 → V := fun ν μ ρ => ∑ σ, orientation μ ν ρ σ • R σ
  have hA : ∀ ν μ ρ, A ν μ ρ = -A ν ρ μ := fun ν μ ρ => by
    simp only [A, ← Finset.sum_neg_distrib, ← neg_smul]
    exact Finset.sum_congr rfl fun σ _ => by rw [orientation_swap]
  have anti : ∀ μ ν, IsNull G (variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ - ∑ ρ, d ρ (A ν μ ρ)) := fun μ ν => by
    simpa only [A, map_sum, map_smul] using c.antisymmetric μ ν
  have M' : ∀ ν k (i : Fin k) (u : Fin k → V) x, Injective x → Lim G x u i (fun μ => variationTensor o j δ z y ν μ) (G k x (update u i (d ν (u i)))) := by
    intro ν k i u x hx
    have a := Lim.lin E hx (M ν k i u x hx) (c5 V o G d E hd (A ν) (hA ν) k i u x hx) 1 (-1)
    rw [one_mul, mul_zero, add_zero] at a
    refine a.congr hx fun μ => ?_
    have h := anti μ ν
    rwa [show (1:ℂ) • variationTensor o j δ z y μ ν + (-1:ℂ) • ∑ ρ, d ρ (A ν μ ρ) - variationTensor o j δ z y ν μ = variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ - ∑ ρ, d ρ (A ν μ ρ) by
      rw [one_smul, neg_one_smul]; abel]
  -- the quotient by the null labels
  let q := (nulls G).mkQ
  have qe : ∀ {a b : V}, IsNull G (a - b) → q a = q b := fun h => (Submodule.Quotient.eq (nulls G)).2 h
  have qz : ∀ {a : V}, IsNull G a ↔ q a = 0 := (Submodule.Quotient.mk_eq_zero (nulls G)).symm
  let D : Fin 4 → (V ⧸ nulls G) →ₗ[ℂ] (V ⧸ nulls G) := fun μ => (nulls G).mapQ (nulls G) (d μ) fun v hv => derives_null hd E μ v hv
  let a : Fin 2 → (V ⧸ nulls G) →ₗ[ℂ] (V ⧸ nulls G) := fun β => (nulls G).mapQ (nulls G) (o.adjointVariation (δ β)) fun v hv => (L' β).null v hv
  let b : Fin 2 → (V ⧸ nulls G) →ₗ[ℂ] (V ⧸ nulls G) := fun β => (nulls G).mapQ (nulls G) (δ β) fun v hv => (L β).null v hv
  have Dq : ∀ μ v, D μ (q v) = q (d μ v) := fun _ _ => rfl
  have aq : ∀ β v, a β (q v) = q (o.adjointVariation (δ β) v) := fun _ _ => rfl
  have bq : ∀ β v, b β (q v) = q (δ β v) := fun _ _ => rfl
  have surj : Surjective q := (nulls G).mkQ_surjective
  have hw : ∀ μ, weight μ = -I * (if μ = 3 then I else 1) := fun μ => by by_cases h3 : μ = 3 <;> simp [weight, h3]
  have cons : ∀ J : Fin 4 → V, IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (J μ)) → ∑ μ, weight μ • D μ (q (J μ)) = 0 := fun J h => by
    have h0 := qz.1 h
    simp only [map_sum, map_smul] at h0
    simp only [hw, mul_smul, Dq, ← Finset.smul_sum, h0, smul_zero]
  have K : ∀ ν, ∑ μ, D μ (q (variationTensor o j δ z y μ ν)) = 0 := fun ν => by
    have h := variation_zero D a b (fun μ α => q (currentOf j z y μ α)) (fun μ α => q (o.star (currentOf j z y μ α))) (sigma ν) (8 * weight ν)
      (fun β μ v => by obtain ⟨v, rfl⟩ := surj v; rw [Dq, aq, aq, Dq]; exact qe ((L' β).comm μ v))
      (fun β μ v => by obtain ⟨v, rfl⟩ := surj v; rw [Dq, bq, bq, Dq]; exact qe ((L β).comm μ v))
      (fun α => cons _ (F α).conserved) (fun α => cons _ (star_conserved E hd (F α).conserved))
    simpa only [variationTensor, aq, bq, map_smul, map_sum, map_add] using h
  have K' : ∀ ν, ∑ μ, D μ (q (variationTensor o j δ z y ν μ)) = 0 := fun ν => by
    have h : ∀ μ, q (variationTensor o j δ z y ν μ) = q (variationTensor o j δ z y μ ν) - ∑ ρ, D ρ (q (A ν μ ρ)) := fun μ => by
      have := qz.1 (anti μ ν)
      rw [map_sub, map_sub, map_sum] at this
      simp only [Dq]
      rw [sub_eq_zero] at this
      rw [← this]; abel
    simp only [h, map_sub, Finset.sum_sub_distrib]
    rw [K, curl_zero D (fun μ ρ v => by obtain ⟨v, rfl⟩ := surj v; simp only [Dq]; exact qe (c4 V o G d E hd μ ρ v)) (fun μ ρ => q (A ν μ ρ)) (fun μ ρ => by rw [hA, map_neg]), sub_zero]
  refine ⟨fun μ ν => ?_, fun ν k i u x hx => ?_, fun A B Q h h' μ ν => ?_, fun μ ν => ?_, fun σ k i u x hx => ?_, c.spin, c.mean, c.generator⟩
  · rw [stressOf, stressOf, add_comm, sub_self]
    exact (nulls G).zero_mem
  · have h : IsNull G (∑ μ, d μ (stressOf o j δ z y μ ν)) := qz.2 (by
      simp only [stressOf, map_sum, map_smul, map_add, ← Dq, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [K, K', add_zero, smul_zero])
    rw [← h k i u x hx, MultilinearMap.map_update_sum]
    exact Finset.sum_congr rfl fun μ _ => (hd μ _ k i u x hx).deriv
  · have h := fun μ ν => qe (c3 V o o' j d δ z y G E t hd F A B Q h h' μ ν)
    refine qz.2 ?_
    simp only [stressOf, map_sub, map_smul, map_add, h, map_sum]
    rw [sub_eq_zero, Finset.sum_comm (f := fun κ l => ((Q κ ν * Q l μ : ℝ) : ℂ) • _)]
    simp only [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (Q m ν), ← smul_add, smul_comm]
  · have h := fun μ ν => qe (c6 V o j d δ z y G E L (fun μ α => (F α).odd μ) μ ν)
    refine qz.2 ?_
    have e : o.star (stressOf o j δ z y μ ν) = (1/2 : ℂ) • (o.star (variationTensor o j δ z y μ ν) + o.star (variationTensor o j δ z y ν μ)) := by
      have h2 : (starRingEnd ℂ) (1/2) = 1/2 := by rw [map_div₀, map_one, map_ofNat]
      rw [stressOf, map_smulₛₗ, map_add, h2]
    rw [map_sub, e, map_smul, map_add, h, h, map_smul, map_smul, map_smul, stressOf, map_smul, map_add, mul_comm (if ν = 3 then (-1:ℂ) else 1), ← smul_add, smul_comm, sub_self]
  · have h := Lim.lin E hx (M σ k i u x hx) (M' σ k i u x hx) (1/2) (1/2)
    rw [← add_mul, show (1/2 + 1/2 : ℂ) = 1 by norm_num, one_mul] at h
    have e := (hd σ (u i) k i u x hx).deriv
    rw [update_eq_self] at e
    rw [e]
    simpa only [Lim, stressOf, smul_add] using h

end
end TargetReconstruction.Current

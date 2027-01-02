import Calibration

/-! # Thermal pairing and the orientation of all ordered sources

Only the ket boundary equation enters the Gaussian identity. For a
propagated pair wave that equation follows from the one-particle
relation A A (1 - P) = P. Taking the empty reference determines the
thermal normalization with its complex phase.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n] {J P Q A : Op n}

theorem boundary_gaussian (hs : Jᵀ = -J) (ho : Jᵀ * J = 1)
    (hp : Pᵀ * J = J * P)
    (hQ : IsStarProjection Q) (hq : Qᵀ * J = J * Q)
    {Ω ψ : Wave n} (hΩ : acts (lineOp Q) Ω = Ω)
    (hψ : ∀ v, acts (boundary J P v) ψ = 0) (x : Grass n) :
    inner ℂ Ω (acts (rawSource J hs x) ψ) =
      inner ℂ Ω (acts (rawSource J hs Paper.top) ψ) *
        berezinOn (gaussianOn (J * (P - (1-Q))) * x) := by
  refine source_from_car _ (rawSource J hs) (reading Ω ψ)
    (fun p => boundary J (1-Q) (Pi.single p 1)) ?_ ?_ ?_ x
  · intro p q
    rw [gen,raw_vector]
    change antiB _ _ = _
    rw [boundary_mixed hs ho,single_dotProduct,one_mul,Pi.single_apply]
    by_cases h : p = q <;> simp [h]
  · intro p y
    change inner ℂ Ω (acts _ ψ) = 0
    rw [act_mul,← act_inner,boundary_bra hs ho hQ hq hΩ,inner_zero_left]
  · intro p y
    rw [boundary_change hs hp hq]
    change inner ℂ Ω (acts _ ψ) = 0
    rw [act_mul,hψ,map_zero,inner_zero_right]

theorem top_on_wave (hs : Jᵀ = -J) (hu : J ∈ unitary (Op n)) (ψ : Wave n) :
    acts (rawSource J hs Paper.top) ψ =
      inner ℂ (pairWave J) ψ • acts (rawSource J hs Paper.top) (vacuum n) := by
  refine top_unique hs hu (acts (rawSource J hs Paper.top)).toLinearMap ?_ ψ
  intro v φ
  change acts (rawSource J hs Paper.top) (acts (raw J v) φ) = 0
  rw [← act_mul,← raw_vector hs,← map_mul,top_kill]
  have he : body (ExteriorAlgebra.ι ℂ v : Grass n) = 0 := by
    rw [vector_gen,map_sum]
    simp [body_gen]
  change acts (rawSource J hs (body (ExteriorAlgebra.ι ℂ v) • Paper.top)) φ = 0
  rw [he,zero_smul,map_zero,act_zero]

theorem oriented_boundary (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (hu : J ∈ unitary (Op n))
    (hp : Pᵀ * J = J * P)
    (hQ : IsStarProjection Q) (hq : Qᵀ * J = J * Q) {ψ : Wave n}
    (hψ : ∀ v, acts (boundary J P v) ψ = 0) (x : Grass n) :
    inner ℂ (filled Q J) (acts (rawSource J hs x) ψ) *
      berezinOn (gaussianOn (J * (Q - (1-Q)))) =
        inner ℂ (pairWave J) ψ * berezinOn (gaussianOn (J * (P - (1-Q))) * x) := by
  have q := reverse_pairing hs ho hq
  have d := filled_sea hQ q hu hs
  have a := sea_gaussian hs ho hQ hq hQ hq d.1 d.1 1
  rw [map_one,act_one,inner_self_eq_norm_sq_to_K,d.2,mul_one,
    top_on_filled hs hu hQ q] at a
  norm_num at a
  rw [boundary_gaussian hs ho hp hQ hq d.1 hψ x,top_on_wave hs hu,inner_smul_right,
    mul_right_comm,mul_assoc (inner ℂ (pairWave J) ψ),← a,mul_one]

theorem erasers_pair {T : Op n} (ht : Tᵀ = -T) (v : n → ℂ) :
    acts (erasers v) (pairWave T) = acts (creators (Tᵀ *ᵥ v)) (pairWave T) := by
  change acts (∑ i, v i • takeF i) _ = acts (∑ j, (Tᵀ *ᵥ v) j • put j) _
  simp only [act_sum,act_smul,Fock.pull ht,coupleRow,Finset.smul_sum,smul_smul,
    Matrix.mulVec,dotProduct,transpose_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem thermal_boundary (hs : Jᵀ = -J) (ho : Jᵀ * J = 1)
    (ha : A * J = J * Aᵀ) (h : A * A * (1-P) = P) (v : n → ℂ) :
    acts (boundary J P v) (acts (quant A) (pairWave J)) = 0 := by
  have ht : (A * J * Aᵀ)ᵀ = -(A * J * Aᵀ) := by
    rw [transpose_mul,transpose_mul,transpose_transpose,hs,neg_mul,mul_neg,mul_assoc]
  have eq : (A * J * Aᵀ)ᵀ * J = A * A := by
    rw [ht,neg_mul,mul_assoc A J,← ha,← mul_assoc A A J,mul_assoc _ J J,
      square_neg hs ho,mul_neg,mul_one,neg_neg]
  rw [pair_cov,boundary_split hs ho,act_sub,erasers_pair ht,
    mulVec_mulVec _ _ J,eq,mulVec_mulVec,h,sub_self]

theorem thermal_gaussian (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (hu : J ∈ unitary (Op n))
    (hp : Pᵀ * J = J * P) (ha : A * J = J * Aᵀ) (h : A * A * (1-P) = P)
    (hQ : IsStarProjection Q) (hq : Qᵀ * J = J * Q) (x : Grass n) :
    inner ℂ (filled Q J) (acts (rawSource J hs x) (acts (quant A) (pairWave J))) *
      berezinOn (gaussianOn (J * (Q - (1-Q)))) =
        inner ℂ (pairWave J) (acts (quant A) (pairWave J)) *
          berezinOn (gaussianOn (J * (P - (1-Q))) * x) :=
  oriented_boundary hs ho hu hp hQ hq (thermal_boundary hs ho ha h) x

theorem thermal_normalization (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (hu : J ∈ unitary (Op n))
    (hp : Pᵀ * J = J * P) (ha : A * J = J * Aᵀ) (h : A * A * (1-P) = P) :
    inner ℂ (pairWave J) (acts (quant A) (pairWave J)) *
      berezinOn (gaussianOn (J * (P - 1))) = berezinOn (gaussianOn (-J)) := by
  have e0 : (0 : Op n) = cutM ∅ := by
    ext i j
    simp [cutM,Matrix.diagonal_apply]
  have hv : filled 0 J = vacuum n := by
    rw [filled,e0,cutLine,cut_oneAct,paired_vac,one_smul]
  have h0 : IsStarProjection (0 : Op n) := e0.symm ▸ cutM_idp ∅
  have a := thermal_gaussian hs ho hu hp ha h h0 (by simp) 1
  rw [map_one,act_one,hv,pair_cov,vacuum,basis_inner,paired_vac,one_mul,sub_zero,
    zero_sub,mul_neg,mul_one,mul_one] at a
  rw [pair_cov]
  exact a.symm

theorem thermal_scalar_square (B J : Op n) :
    inner ℂ (pairWave J) (acts (quant (star B * B)) (pairWave J)) =
      (‖acts (quant B) (pairWave J)‖ : ℂ)^2 := by
  rw [quant_mul,quant_star,act_mul,← act_inner,star_star]
  exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (acts (quant B) (pairWave J))

end
end Paper.Occupied

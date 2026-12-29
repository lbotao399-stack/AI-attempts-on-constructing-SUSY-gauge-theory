import XuGap.OriginalMixedScaleVolume944

/-! Original Energy Proposition 1 one-cluster normalization and the
self-consistent coarse threshold. The cluster-scale factors are
individual Xi_q, never one fitted common scale for all groups. -/
noncomputable section
open scoped BigOperators
namespace XuGap
set_option maxHeartbeats 1000000

theorem originalMixedOneGroupFine944 {Ξ M P p g C C':ℝ}
    (hΞ:2≤Ξ) (hM:1≤M) (hP:0≤P) (hPX:P≤Ξ)
    (_hp:0≤p) (hg:0≤g)
    (hC:C+2≤C')
    (pl:p≤P*M^(1/4:ℝ))
    (gl:g≤Ξ^(-C')*Ξ^C*M^(-1/2:ℝ)):
    p*g≤Ξ⁻¹ := by
  have ξp:0<Ξ:=by linarith
  have Mp:0<M:=zero_lt_one.trans_le hM
  have a:=mul_le_mul pl gl hg (by positivity)
  refine a.trans ?_
  have e:(P*M^(1/4:ℝ))*(Ξ^(-C')*Ξ^C*M^(-1/2:ℝ))=
      P*Ξ^(C-C')*M^(-1/4:ℝ):=by
    calc
      _ = P*(Ξ^(-C')*Ξ^C)*(M^(1/4:ℝ)*M^(-1/2:ℝ)):=by ring
      _ = _ := by
        rw [←Real.rpow_add ξp,←Real.rpow_add Mp]
        congr 3 <;> ring
  rw [e]
  have ho:Ξ^(C-C')≤Ξ^(-2:ℝ):=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hm:M^(-1/4:ℝ)≤1:=by
    simpa using (Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (-1/4:ℝ)≤0))
  refine (mul_le_of_le_one_right (by positivity) hm).trans ?_
  have b:=mul_le_mul hPX ho (Real.rpow_nonneg ξp.le _) (by positivity : 0≤Ξ)
  exact b.trans_eq (by
    rw [Real.rpow_neg ξp.le]
    field_simp [ξp.ne']; ring)

theorem originalMixedOneGroupCoarse944 {Ξ M P p g C C' ε:ℝ}
    (hΞ:2≤Ξ) (hM:1≤M) (hP:0≤P) (hPX:P≤Ξ)
    (_hp:0≤p) (hg:0≤g) (he:0≤ε)
    (hC:C+3≤C') (pl:p≤P)
    (gl:g≤Ξ^(-C')*Ξ^C*(M^(-ε/2)+M^(-2:ℝ))):
    p*g≤Ξ⁻¹ := by
  have ξp:0<Ξ:=by linarith
  have a:=mul_le_mul pl gl hg hP
  refine a.trans ?_
  have e:P*(Ξ^(-C')*Ξ^C*(M^(-ε/2)+M^(-2:ℝ)))=
      P*Ξ^(C-C')*(M^(-ε/2)+M^(-2:ℝ)):=by
    rw [←Real.rpow_add ξp]
    ring
  rw [e]
  have ho:Ξ^(C-C')≤Ξ^(-3:ℝ):=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h1:M^(-ε/2)≤1:=by
    simpa using (Real.rpow_le_rpow_of_exponent_le hM (show -ε/2≤0 by linarith))
  have h2:M^(-2:ℝ)≤1:=by
    simpa using (Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (-2:ℝ)≤0))
  have b:=mul_le_mul hPX ho (Real.rpow_nonneg ξp.le _) (by positivity : 0≤Ξ)
  calc
    _ ≤ (Ξ*Ξ^(-3:ℝ))*2:=mul_le_mul b (by linarith) (by positivity) (by positivity)
    _ = Ξ⁻¹^2*2:=by
      have e3:Ξ^(-3:ℝ)=(Ξ^(3:ℕ))⁻¹:=by
        rw [Real.rpow_neg ξp.le]
        exact congrArg Inv.inv (Real.rpow_natCast Ξ 3)
      rw [e3]
      field_simp [ξp.ne']
      ring
    _ ≤ Ξ⁻¹:=by
      rw [inv_pow,←div_eq_inv_mul]
      apply (div_le_iff₀ (show 0<Ξ^2 by positivity)).mpr
      rw [show Ξ⁻¹ * Ξ^2=Ξ by field_simp [ξp.ne']; ring]
      exact hΞ

/-- The actual original coarse induction needs no extra assumption
that p_s*h_(s+1) is already uniformly small. It follows from the
initial λ=P^{-10}, p_s≤P0 M_s and fixed small P0*C. -/
theorem originalMixedCoarseBootstrap944 (M h p Cj:ℕ→ℝ) (l0:ℕ)
    (hM:∀ s,1≤M s) (grow:∀ s,2*M s≤M (s+1))
    (hh:∀ s,0≤h s) (hp:∀ s,0≤p s)
    {C P0:ℝ} (hC:0≤C) (hP0:0≤P0)
    (small:P0*C≤1/4)
    (poly:∀ s,s<l0→p s≤P0*M s)
    (linear:∀ s,s<l0→Cj s≤(M (s+1)/M s)^((17:ℝ)/20)/4)
    (rec:∀ s,s<l0→h s≤Cj s*(M (s+1)/M s)*h (s+1)+
      ∑' i:ℕ,(p s)^(i+1)*(h (s+1))^(i+2))
    (initial:h l0≤C*(M l0)⁻¹^10):
    ∀ s,s≤l0→ h s≤C*(M s)⁻¹^2*(M l0)⁻¹^8:=by
  have pos (s:ℕ):0<M s:=zero_lt_one.trans_le (hM s)
  intro s hs
  have step0 : ∀ k<l0,s≤k→h (k+1)≤C*(M (k+1))⁻¹^2*(M l0)⁻¹^8 →
      h k≤C*(M k)⁻¹^2*(M l0)⁻¹^8 := by
    intro k hk _ ih
    have ml:M k≤M (k+1):=by linarith [grow k,hM k]
    have L:1≤M (k+1)/M k:=(le_div_iff₀ (pos k)).mpr (by simpa using ml)
    have pMk:0<M k:=pos k
    have pMkp:0<M (k+1):=pos (k+1)
    have pM0:0<M l0:=pos l0
    have e : M k * (M (k+1))⁻¹^2 ≤ 1:=by
      rw [inv_pow,←div_eq_mul_inv]
      exact (div_le_iff₀ (pow_pos pMkp 2)).mpr (by
        simp only [one_mul]; nlinarith [ml,hM (k+1)])
    have f:(M l0)⁻¹^8≤1:=by
      rw [inv_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (hM l0))
    have sm:p k*h (k+1)≤1/4:=by
      refine (mul_le_mul (poly k hk) ih (hh _) (by positivity)).trans ?_
      calc
        _ = P0*C*(M k*(M (k+1))⁻¹^2)*(M l0)⁻¹^8:=by ring
        _ ≤ P0*C:=by
          exact (mul_le_of_le_one_right (by positivity) f).trans
            (mul_le_of_le_one_right (by positivity) e)
        _ ≤ _ := small
    have step:=originalMixedCoarseStep944 L (hp k) (hh (k+1)) (linear k hk) sm (rec k hk)
    refine step.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    have ee : (M (k+1)/M k)^2*(M (k+1))⁻¹^2=(M k)⁻¹^2:=by
      rw [div_pow,inv_pow,inv_pow]
      rw [div_eq_mul_inv,mul_comm ((M (k+1))^2) ((M k)^2)⁻¹,mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 pMkp.ne'),mul_one]
    calc
      _ = C*((M (k+1)/M k)^2*(M (k+1))⁻¹^2)*(M l0)⁻¹^8:=by ring
      _ = _ := by rw [ee]
  have base:h l0≤C*(M l0)⁻¹^2*(M l0)⁻¹^8 :=
    initial.trans_eq (by rw [mul_assoc,←pow_add])
  exact Nat.decreasingInduction' step0 hs base

#print axioms XuGap.originalMixedOneGroupFine944
#print axioms XuGap.originalMixedOneGroupCoarse944
#print axioms XuGap.originalMixedCoarseBootstrap944
end XuGap

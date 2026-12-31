import TargetReconstruction.Rotation.PolyPolar
import TargetReconstruction.Rotation.PolyGauss

/-! # Polynomial bounds and the two stress approximations -/

namespace TargetReconstruction.Rotation
open MeasureTheory Complex Filter Paper
noncomputable section

theorem polynomialBound : PolynomialBound := Poly.bound

namespace Poly

variable {K : Kern}

private lemma normalized (hf : FiniteOnSpheres K) :
    ∃ d : ℕ, ∀ r : ℝ, 0 < r → ∀ i j : Pair, ∃ p : MP, p.totalDegree ≤ d ∧ On (entry K i j) r p := by
  obtain ⟨d,h⟩ := hf
  refine ⟨d,fun r hr i j => ?_⟩
  obtain ⟨P,hP,hp⟩ := h i.1 i.2 j.1 j.2 r hr
  obtain ⟨Q,hQ,hq⟩ := scale hP r
  refine ⟨MvPolynomial.C (tensorSign i.1 i.2) * Q,
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hQ),fun x hx => ?_⟩
  have hn : ‖r • x‖ = r := by rw [norm_smul,hx,mul_one, Real.norm_of_nonneg hr.le]
  rw [entry,hp _ hn]
  unfold at' at *
  rw [map_mul,MvPolynomial.eval_C,hq]
  simp

private lemma unscale {a b : Pair} {r E : ℝ} (hr : 0 < r)
    {p Q : MP} (hon : On (entry K a b) r p) (hQ : Q.totalDegree ≤ 3)
    (h : ∀ x : Space, ‖x‖ = 1 → ‖at' p (fun i => x i) - at' Q (fun i => x i)‖ ≤ E) :
    ∃ P : MP, P.totalDegree ≤ 3 ∧ ∀ x : Space, ‖x‖ = r →
      ‖K a.1 a.2 b.1 b.2 x - at' P (fun i => x i)‖ ≤ E := by
  obtain ⟨R,hR,ev⟩ := scale hQ r⁻¹
  let s := tensorSign a.1 a.2
  have hs : s ≠ 0 := norm_ne_zero_iff.mp (by rw [show s = tensorSign _ _ from rfl,sign_norm]; norm_num)
  refine ⟨MvPolynomial.C s⁻¹ * R, (MvPolynomial.totalDegree_mul _ _).trans
    (by simpa using hR),fun x hx => ?_⟩
  have hn : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul,hx,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne']
  have eq : at' R (fun i => x i) = at' Q (fun i => (r⁻¹ • x) i) := by rw [ev]; simp
  have k := h _ hn
  rw [← hon _ hn,smul_inv_smul₀ hr.ne',← eq,entry] at k
  refine le_trans (le_of_eq ?_) k
  rw [← one_mul ‖_‖,← sign_norm a.1 a.2,← norm_mul,mul_sub]
  unfold at'
  rw [map_mul,MvPolynomial.eval_C,mul_inv_cancel_left₀ hs]

private lemma compact_bound (hk : StressPair K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : Pair,
    ∀ x : Space, 1 ≤ ‖x‖ → ‖x‖ ≤ 4 → ‖K a.1 a.2 b.1 b.2 x‖ ≤ B := by
  let S := Metric.closedBall (0:Space) 4 ∩ {x : Space | 1 ≤ ‖x‖}
  have co : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have sub : S ⊆ {x : Space | x ≠ 0} := fun x hx => norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx.2)
  have h (i : Pair × Pair) := co.exists_bound_of_continuousOn
    ((hk.smooth i.1.1 i.1.2 i.2.1 i.2.2).continuousOn.mono sub)
  choose C hC using h
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨|B|,abs_nonneg _,fun a b x hx hx' => ?_⟩
  exact (hC (a,b) x ⟨by simpa using hx',hx⟩).trans
    ((hB (Set.mem_range_self (a,b))).trans (le_abs_self B))

private lemma uniform (hk : StressPair K) (d n : ℕ)
    (hd : n = 0 ∨ n = 2 ∧ Decay K 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r → ∀ P : Pair → Pair → MP,
    (∀ i j, (P i j).totalDegree ≤ d ∧ On (entry K i j) r (P i j)) →
    ∀ i j, Tube (P i j) r (2 * (C / r^n)) := by
  have h (a : Pair) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r → ∀ p : MP,
      p.totalDegree ≤ d → On (entry K a a) r p → Tube p r (C / r^n) := by
    obtain ⟨m,hm,h⟩ := diagonal hk a
    apply scalar h
    rcases hd with h0|⟨h2,M,hM⟩
    · exact Or.inl h0
    refine Or.inr ⟨h2,|M|,abs_nonneg _,fun r hr => ?_⟩
    rw [entry,norm_mul,sign_norm,one_mul]
    exact (hM a.1 a.2 r hr).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  choose C _ hC using h
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨|B|,abs_nonneg _,fun r hr P hp i j η hlo hhi e he => ?_⟩
  have hη := Real.exp_le_exp.mp (show Real.exp 0 ≤ Real.exp η by rw [Real.exp_zero]; linarith)
  apply matrix_bound hk (by linarith : 2 ≤ r) hη hhi he (fun a b => (hp a b).2) _ i j
  intro a
  exact (hC a r hr _ (hp a a).1 (hp a a).2 η hlo hhi e he).trans
    (div_le_div_of_nonneg_right ((hB (Set.mem_range_self a)).trans (le_abs_self B)) (by positivity))

lemma approx (hk : StressPair K) (hf : FiniteOnSpheres K) (n : ℕ)
    (hd : n = 0 ∨ n = 2 ∧ Decay K 4) : Approx K (n+4) := by
  obtain ⟨d,h⟩ := normalized hf
  obtain ⟨B,hB,hk'⟩ := compact_bound hk
  obtain ⟨M,hM,hm⟩ := uniform hk d n hd
  obtain ⟨C,hC⟩ := polynomialBound d
  refine ⟨max (B * 4^(n+4)) (C*2*M),fun μ ν κ l r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  by_cases h4 : 4 ≤ r
  · choose P hp using h r hr0
    let a : Pair := (μ,ν)
    let b : Pair := (κ,l)
    obtain ⟨Q,hQ,hq⟩ := hC (P a b) (hp a b).1 r _ (by linarith)
      (by positivity) (hm r h4 P hp a b)
    apply unscale (a:=a) (b:=b) hr0 (hp a b).2 hQ
    intro x hx
    apply (hq x hx).trans
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  · refine ⟨0,by simp,fun x hx => ?_⟩
    simp only [at',map_zero,sub_zero]
    apply (hk' (μ,ν) (κ,l) x (by rwa [hx]) (by rw [hx]; linarith)).trans
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (by linarith) _) hB

end Poly

theorem firstApprox : FirstApprox :=
  fun _ hk hf => Poly.approx hk hf 0 (.inl rfl)

theorem secondApprox : SecondApprox :=
  fun _ hk hf hd => Poly.approx hk hf 2 (.inr ⟨rfl,hd⟩)

end
end TargetReconstruction.Rotation


import TargetReconstruction.Periodic.EnergyPiece

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
variable {n m : ℕ}

/-- Choose the number of pairs in a cell to make each time step comparable to ε. -/
theorem scale {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (M : ℕ) (e : ℝ), 0 < M ∧ ℓ = 2*M*e ∧ 0 < e ∧ 4*e ≤ ε ∧ a*ε ≤ e := by
  set a := ℓ / (2 * (2 * ℓ + 1)) with ha
  refine ⟨a, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 2 * ℓ / ε ≤ M ∧ (M : ℝ) < 2 * ℓ / ε + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have M0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM1
  have hM : 0 < M := by exact_mod_cast M0
  rw [div_le_iff₀ hε] at hM1
  have hM3 : M * ε < 2 * ℓ + 1 := by
    have := mul_lt_mul_of_pos_right hM2 hε
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
    linarith
  set e := ℓ / (2 * M) with he
  have e0' : 0 < e := by positivity
  have eM : ℓ = 2 * M * e := by rw [he]; field_simp
  have e4 : 4 * e ≤ ε := by
    have : M * (4 * e) ≤ M * ε := by rw [show M * (4 * e) = 2 * (2 * M * e) by ring, ← eM]; exact hM1
    exact le_of_mul_le_mul_left this M0
  have ec : a * ε ≤ e := by
    rw [ha, he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨M, e, hM, eM, e0', e4, ec⟩

theorem combine {C D p a ε e S : ℝ} {K N : ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : 0 ≤ p) (ha : 0 < a) (hε : 0 < ε) (he : a*ε ≤ e) (hs : S ≤ D / (e/4)^N * p) :
    C / e^K * S ≤ C*D*4^N / a^(K+N) / ε^(K+N) * p := by
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) he
  calc
    _ ≤ C / e^K * (D / (e/4)^N * p) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C*D*4^N / e^(K+N) * p := by rw [pow_add, div_pow, div_eq_mul_inv D, inv_div]; ring
    _ ≤ C*D*4^N / (a*ε)^(K+N) * p := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) he _)) hp
    _ = _ := by rw [mul_pow, div_div]

/-- Sum the insertion estimates over a decomposition into small cubes. -/
theorem estimate (split : SplitNode) {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ValueLaws o G)
    (H : Bound o G) (v : V) (hc : ChainBound o G ℓ v) :
    ∃ (L : ℕ) (B : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : Test, HasCompactSupport f →
      (∀ x ∈ tsupport f, |x 3| ≤ ε/2) → ∀ {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ)
        (F : Fin n → Pos V) (U : Fin m → Pos V),
      ‖el G o ε v f c d F U‖ ≤ B / ε^L * s.sup (schwartzSeminormFamily ℂ Space ℂ) f *
        √(IP G o c c F F).re * √(IP G o d d U U).re := by
  obtain ⟨C,K,r,hC,hchain⟩ := hc
  obtain ⟨D,N,s,hD,hsplit⟩ := split r
  obtain ⟨a,ha,hscale⟩ := scale hℓ
  refine ⟨K+N, C*D*4^N / a^(K+N), s, ?_⟩
  intro ε hε hε1 f hf hs n m c d F U
  obtain ⟨M,e,hM,eq,he,he4,hae⟩ := hscale ε hε hε1
  obtain ⟨k,y,g,ef,hg,hsum⟩ := hsplit f hf (e/4) (by positivity) (by linarith)
  have piece (l : Fin k) : ‖el G o ε v (g l) c d F U‖ ≤
      C / e^K * size r (g l) * √(IP G o c c F F).re * √(IP G o d d U U).re := by
    have gc : HasCompactSupport (g l) := hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (hg l).1
    obtain ⟨t,b,t1,t2,hb,hnear⟩ := recenter he he4 (fun x hx => hs x ((hg l).1 hx)) (hg l).2
    have small : Small e (move (-t) (g l)) := by
      refine ⟨he, compact_move gc _, fun x hx => ?_⟩
      simpa only [hb, sub_zero] using hnear x hx 3
    have chain := hchain M e hM eq he (by linarith) _ b small.compact hb hnear
    have hX : 0 ≤ C / e^K * size r (move (-t) (g l)) :=
      mul_nonneg (by positivity) (apply_nonneg _ _)
    refine (piece_le h H t1 t2 v small hX chain c d F U).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (size_move _ _ _) (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [el_sum h hε hf hs v g (fun l => (hg l).1) Finset.univ ef]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => piece l)).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (combine hC hD (apply_nonneg _ _) ha hε hae hsum) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Energy

open Energy in
/-- The energy bound for every label follows from chain growth and bounded translations. -/
theorem energyNode : EnergyNode := by
  intro split V _ _ o G ℓ hℓ h hc H v
  obtain ⟨N,C,s,he⟩ := estimate split hℓ h H v (hc v)
  refine ⟨N,C,s,?_⟩
  intro ε hε hε1 f hf hs n m c d w w' e u u' e' hw hu
  let F : Fin n → Pos V := fun i => ⟨w i, (hw i).1⟩
  let U : Fin m → Pos V := fun j => ⟨u j, (hu j).1⟩
  have ew : w' = fun i => rf o (w i) := funext fun i => eq_rf (hw i).2.1
  have eu : u' = fun j => rf o (u j) := funext fun j => eq_rf (hu j).2.1
  have ee : e = fun i => rf o (back ε (w i)) := by
    funext i
    obtain ⟨l,hl,hr⟩ := (hw i).2.2
    rw [eq_rf hr, Energy.eq_back hl]
  have ee' : e' = fun j => back ε (u j) := funext fun j => Energy.eq_back (hu j).2.2
  rw [ew, eu, ee, ee']
  exact he ε hε hε1 f hf hs c d F U

end
end TargetReconstruction.Periodic

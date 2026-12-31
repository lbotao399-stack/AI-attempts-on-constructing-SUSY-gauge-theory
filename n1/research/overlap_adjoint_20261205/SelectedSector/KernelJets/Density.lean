import KernelJets.Exponential

/-! Exact quotient for the moving normalized complex marginal on the same real variables. Its value at the reference point is one. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : E → Matrix ι ι ℝ) (u : E)
    (pos : ∀ w, (A w).PosDef)
    (hd : 0 ≤ D) (hb : 0 ≤ B)
    (data : ∀ i j, priced K u D B (fun w => A w i j))
    (inv : ∀ i j, ‖(A u)⁻¹ i j‖ ≤ B)
variable (Z : E → ι → ℝ) {R L : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (dz : ContDiff ℝ K Z)
    (velocity : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z u‖ ≤ R*L^k)
variable (β : ℂ) (hp : 0 < β.re)
open MagneticGrid

def rate (n K : ℕ) (β : ℂ) (D B L R : ℝ) :=
  normalRate n K D B +
    expRate K β (quadraticRate n K D B L) (quadraticSize n B R)

theorem rate_nn {n : ℕ} {β : ℂ} (hd : 0 ≤ D) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    0 ≤ rate n K β D B L R :=
  add_nonneg (normalRate_nn hd hb)
    (expRate_nn (quadraticRate_nn hd hb hl) (by unfold quadraticSize; positivity))

theorem density_ne {Q : Matrix ι ι ℝ} (h : Q.PosDef) (β : ℂ) (hβ : 0 < β.re) (z : ι → ℝ) :
    originalJoinedDensity944 Q β z ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (partition_ne Q h β hβ)

include pos hd hb data inv hr hl dz velocity hp in
theorem ratio :
    priced K u (rate (Fintype.card ι) K β D B L R * energy (Z u)) 1
      (fun w => originalJoinedDensity944 (A w)⁻¹ β (Z w) /
        originalJoinedDensity944 (A u)⁻¹ β (Z u)) := by
  have q := quadratic A u pos hd hb data inv Z hr hl dz velocity
  have e := difference β _ (energy_one (Z u)) (quadraticRate_nn hd hb hl)
    (by unfold quadraticSize; positivity) q
  have h := (normalizer A u pos hd hb data inv β hp).mul e
  rw [one_mul] at h
  have hn := normalRate_nn (K := K) (n := Fintype.card ι) hd hb
  have en := expRate_nn (K := K) (β := β)
    (quadraticRate_nn (n := Fintype.card ι) (K := K) hd hb hl)
    (by unfold quadraticSize; positivity : 0 ≤ quadraticSize (Fintype.card ι) B R)
  have f := energy_one (Z u)
  have ep := energy_pos (Z u)
  have v := h.enlarge (by positivity) (show _ ≤ rate (Fintype.card ι) K β D B L R * energy (Z u) by
    rw [rate,add_mul]
    exact add_le_add (le_mul_of_one_le_right hn f) le_rfl) zero_le_one le_rfl
  convert! v using 1
  funext w
  rw [originalJoinedDensity944,originalJoinedDensity944,Complex.exp_sub]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.rate
#print axioms XuGap.KernelJets.rate_nn
#print axioms XuGap.KernelJets.density_ne
#print axioms XuGap.KernelJets.ratio

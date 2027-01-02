import KernelJets.Jacobian

/-! Kernel score of (12.7) for the normalized complex law. The derivatives are whole-array Fréchet derivatives. The scalar chart factors are still present in the differentiated density. -/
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
variable {J : Type} [Fintype J] (j : J → E → ℝ) {c H C : ℝ}
    (hc : 0 < c) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (positive : ∀ i a, 0 < j i a)
    (protect : ∀ i, c ≤ j i u) (jac : ∀ i, priced K u H C (j i))
variable {g : ℝ} (hg : 0 < g) (dim : ℕ)

include pos hd hb data inv hr hl dz velocity hp hc hH hC positive protect jac hg in
theorem full :
    priced K u ((jacRate (Fintype.card J) K c H C + rate (Fintype.card ι) K β D B L R) * energy (Z u)) 1
      (fun w => held A β Z j g dim w / held A β Z j g dim u) := by
  have p := toComplex u (haar u j hc hH hC positive protect jac)
  have v := p.mul (ratio A u pos hd hb data inv Z hr hl dz velocity β hp)
  rw [one_mul] at v
  simp_rw [held_ratio A u Z β j positive hg dim]
  have nn := jacRate_nn (n := Fintype.card J) (K := K) hc hH hC
  have np := rate_nn (n := Fintype.card ι) (K := K) (β := β) (R := R) hd hb hl
  have ne := energy_pos (Z u)
  exact v.enlarge (by positivity)
    (by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right nn (energy_one _)) le_rfl)
    zero_le_one le_rfl

theorem relative_derivative {f : E → ℂ} (df : ContDiff ℝ K f) (k : ℕ) (hk : k ≤ K)
    (v : Fin k → E) :
    iteratedFDeriv ℝ k (fun w => f w / f u) u v =
      iteratedFDeriv ℝ k f u v / f u := by
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  have eq : (fun w => f w / f u) = (f u)⁻¹ • f := by
    funext w
    simp [div_eq_mul_inv,mul_comm]
  rw [eq,iteratedFDeriv_const_smul_apply (df.of_le hn).contDiffAt]
  simp [div_eq_mul_inv,mul_comm]

include pos hd hb data inv hr hl dz velocity hp hc hH hC positive protect jac hg in
theorem score :
    ContDiff ℝ K (held A β Z j g dim) ∧
    ∀ k, k ≤ K → ∀ v : Fin k → E, (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ k (held A β Z j g dim) u v / held A β Z j g dim u‖ ≤
        (jacRate (Fintype.card J) K c H C + rate (Fintype.card ι) K β D B L R)^k * (1 + ∑ i, (Z u i)^2)^k := by
  have v := full A u pos hd hb data inv Z hr hl dz velocity β hp j hc hH hC positive protect jac hg dim
  have nz := held_ne A pos Z β hp j positive hg dim u
  have df : ContDiff ℝ K (held A β Z j g dim) := by
    simpa only [div_mul_cancel₀ _ nz] using v.1.mul (contDiff_const (c := held A β Z j g dim u))
  refine ⟨df,fun k hk dirs unit => ?_⟩
  rw [← relative_derivative u df k hk dirs]
  have b := v.2 k hk
  rw [mul_one,mul_pow] at b
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans b)
  exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => unit i)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.full
#print axioms XuGap.KernelJets.relative_derivative
#print axioms XuGap.KernelJets.score

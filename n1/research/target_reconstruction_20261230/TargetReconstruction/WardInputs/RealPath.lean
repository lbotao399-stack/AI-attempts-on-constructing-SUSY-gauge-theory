import TargetReconstruction.WardInputs.Nodes
import Recon.Proof.KAK

namespace TargetReconstruction.Ward.Real
open Matrix Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

/-- An entire curve of matrices has holomorphic entries. -/
def Entire (A : ℂ → SL2) : Prop := ∀ i j, Differentiable ℂ fun z => (A z).val i j

/-- Matrix multiplication preserves holomorphy of the entries. -/
theorem Entire.mul {A B : ℂ → SL2} (ha : Entire A) (hb : Entire B) :
    Entire fun z => A z * B z := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ => (ha i k).mul (hb k j)

/-- Inversion on the special linear group is given by the adjugate. -/
theorem Entire.inv {A : ℂ → SL2} (ha : Entire A) : Entire fun z => (A z)⁻¹ := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ha 1 1
  · exact (ha 0 1).neg
  · exact (ha 1 0).neg
  · exact ha 0 0

/-- The diagonal factor of the Cartan decomposition with complex parameter. -/
def diagExp (s : ℂ) : SL2 :=
  ⟨!![exp s, 0; 0, exp (-s)], by rw [Matrix.det_fin_two_of, ← exp_add]; simp⟩

/-- The diagonal factor is unitary on the imaginary axis. -/
theorem diagExp_unitary (s : ℂ) (hs : conj s = -s) :
    (diagExp s).val ∈ unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagExp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      ← Complex.exp_conj, hs, ← Complex.exp_add]

/-- Scaling the parameter of the diagonal factor gives an entire curve. -/
theorem diagExp_entire (a : ℂ) : Entire fun z => diagExp (a * z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diagExp] <;> fun_prop

/-- Every matrix is reached at one by an entire curve unitary on the imaginary axis. -/
theorem exists_curve (A : SL2) :
    ∃ a : ℂ → SL2, Entire a ∧ (∀ t : ℝ, (a (t * I)).val ∈ unitaryGroup (Fin 2) ℂ) ∧ a 1 = A := by
  obtain ⟨u, v, q, hu, hv, _, e⟩ := Recon.kak A
  let r : ℝ := q / 2
  have hc (w : SL2) : Entire (fun _ => w) := fun _ _ => differentiable_const _
  refine ⟨fun z => u * diagExp (r * z) * v, ((hc u).mul (diagExp_entire r)).mul (hc v), ?_, ?_⟩
  · intro t
    have h := diagExp_unitary (r * (t * I)) (by simp)
    exact (unitaryGroup (Fin 2) ℂ).mul_mem ((unitaryGroup (Fin 2) ℂ).mul_mem hu h) hv
  · have hd : diagExp r = Recon.aa q := by
      apply Subtype.ext
      simp only [diagExp, Recon.aa, r, Complex.ofReal_exp, Complex.ofReal_neg]
    simpa only [mul_one, hd] using e.symm

/-- An entire function vanishing on the imaginary axis vanishes at one. -/
theorem zero_at_one (f : ℂ → ℂ) (df : Differentiable ℂ f) (hf : ∀ t : ℝ, f (t * I) = 0) :
    f 1 = 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t h => by simpa using h⟩
    have c : Continuous (fun t : ℝ => (t:ℂ) * I) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha := df.differentiableOn.analyticOnNhd isOpen_univ
  exact ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    (ht.frequently (Eventually.of_forall hf).frequently) (Set.mem_univ 1)

end
end TargetReconstruction.Ward.Real

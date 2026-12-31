import TargetReconstruction.Periodic.Nodes

/-! # Rotations and perturbations of finite configurations -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Point
variable {V : Type}

variable {k : ℕ}

theorem quat_inj : Function.Injective quaternion := by
  intro x y h
  have a := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
  have b := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h
  simp [quaternion,pauli,Fin.sum_univ_three,Complex.ext_iff] at a b
  ext i; fin_cases i <;> simp_all

theorem quat_det (x : Space) : (quaternion x).det = (‖x‖ : ℂ)^2 := by
  rw [← ofReal_pow,EuclideanSpace.norm_sq_eq]
  simp [quaternion,pauli,Fin.sum_univ_three,Fin.sum_univ_four,det_fin_two,Complex.ext_iff,pow_two] ; constructor <;> ring

/-- The action on quaternions determines a linear isometry of real space. -/
theorem turn {A B : SL2} (h : RightAngle A B) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ x y : Space,
      quaternion y = A.val * quaternion x * B.valᵀ ↔ y = L x := by
  obtain ⟨R,hR,_⟩ := h.2.2
  let T := R.toEuclideanLin
  have he (x) : quaternion (T x) = A.val * quaternion x * B.valᵀ := hR x
  have hn (x) : ‖T x‖ = ‖x‖ := by
    have e := congrArg Matrix.det (he x)
    rw [quat_det,det_mul,det_mul,det_transpose,A.property,B.property,
      one_mul,mul_one,quat_det,← ofReal_pow,← ofReal_pow,ofReal_inj] at e
    nlinarith [norm_nonneg (T x),norm_nonneg x]
  let U : Space →ₗᵢ[ℝ] Space := ⟨T,hn⟩
  refine ⟨U.toLinearIsometryEquiv rfl,fun x y => ?_⟩
  rw [← he]
  exact quat_inj.eq_iff

def Distinct (y : Fin k → Space) := Function.Injective fun i => y i 3

theorem inj {y : Fin k → Space} (h : Distinct y) : Function.Injective y :=
  fun _ _ e => h (congrArg (fun x : Space => x 3) e)

theorem direction (L : Space ≃ₗᵢ[ℝ] Space) :
    ∃ z : Space, z 3 ≠ 0 ∧ L z 3 ≠ 0 := by
  by_cases h : L e₃ 3 = 0
  · by_cases h' : L.symm e₃ 3 = 0
    · exact ⟨e₃ + L.symm e₃, by rw [PiLp.add_apply,h']; simp [e₃],
        by rw [map_add,PiLp.add_apply,h,L.apply_symm_apply]; simp [e₃]⟩
    · exact ⟨_,h',by rw [L.apply_symm_apply]; simp [e₃]⟩
  · exact ⟨e₃,by simp [e₃],h⟩

def perturb (y : Fin k → Space) (z : Space) (r : ℝ) (i : Fin k) :=
  y i + (r * i.val) • z

theorem approaching (y : Fin k → Space) (z : Space) :
    Tendsto (perturb y z) (𝓝[>] 0) (𝓝 y) := by
  have h : Continuous (perturb y z) := by unfold perturb; fun_prop
  have he : perturb y z 0 = y := by funext i; simp [perturb]
  simpa only [he] using
    (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

theorem different (y : Fin k → Space) {z : Space} (hz : z 3 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Distinct (perturb y z r) := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      perturb y z r i 3 ≠ perturb y z r j 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : y i 3 = y j 3
    · filter_upwards [self_mem_nhdsWithin] with r hr hij
      have hr' : 0 < r := hr
      simp only [perturb, PiLp.add_apply, PiLp.smul_apply,smul_eq_mul,h,ne_eq,add_right_inj]
      intro e
      have hn := mul_left_cancel₀ hr'.ne' (mul_right_cancel₀ hz e)
      exact hij (Fin.ext (by exact_mod_cast hn))
    · have ho : IsOpen {x : Fin k → Space | x i 3 ≠ x j 3} :=
        isOpen_ne_fun (by fun_prop) (by fun_prop)
      exact ((approaching y z).eventually (ho.eventually_mem h)).mono fun _ h _ => h
  exact he.mono fun _ h _ _ e => by_contra fun hn => h _ _ hn e

/-- Perturbations separate all times in both coordinate frames. -/
theorem extend (L : Space ≃ₗᵢ[ℝ] Space) (y : Fin k → Space)
    {F H : (Fin k → Space) → ℂ} (hf : ContinuousAt F y) (hh : ContinuousAt H y)
    (he : ∀ x, Distinct x → Distinct (L ∘ x) → F x = H x) : F y = H y := by
  obtain ⟨z,hz,hz'⟩ := direction L
  have ht := approaching y z
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hh.tendsto.comp ht) ?_
  filter_upwards [different y hz,different (L ∘ y) hz'] with r hr hr'
  apply he _ hr
  simpa only [Distinct,Function.comp_apply,perturb,map_add,map_smul] using hr'

end Point
end
end TargetReconstruction.Periodic

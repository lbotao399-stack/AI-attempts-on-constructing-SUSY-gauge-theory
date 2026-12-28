import XuGap.MagneticLandauGaussian947
import XuGap.MagneticLandauResidue947

namespace XuGap.MagneticLandauModeKernel947
open scoped BigOperators
open XuGap.MagneticLandauGaussian947 XuGap.MagneticLandauResidue947
noncomputable section

def slope (m : ℕ) : ℝ := 2*Real.pi*(m:ℝ)
def center (m : ℕ) (k : ℤ) : ℝ := (k:ℝ)/(m:ℝ)

theorem affine_eq (m : ℕ) (hm : 0 < m) (k : ℤ) (x : ℝ) :
    2*Real.pi*((m:ℝ)*x-(k:ℝ)) = slope m*(x-center m k) := by
  unfold slope center
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- Every mode solving the magnetic first-order ODE is a Gaussian
around its actual Fourier momentum center k/m. -/
theorem centered_mode_formula (m : ℕ) (hm : 0 < m) (k : ℤ)
    (f : ℝ→ℂ)
    (hf : ∀ x, HasDerivAt f ((-(2*Real.pi*((m:ℝ)*x-(k:ℝ)))) • f x) x)
    (x : ℝ) :
    f x = Real.exp (-(slope m/2)*(x-center m k)^2) • f (center m k) := by
  let c := center m k
  let g : ℝ→ℂ := fun t => f (t+c)
  have hg (t : ℝ) : HasDerivAt g ((-(slope m*t)) • g t) t := by
    have h := (hf (t+c)).comp_add_const t c
    rw [affine_eq m hm k] at h
    have he : t+c-center m k = t := by dsimp [c]; ring
    rw [he] at h
    exact h
  have hh := gaussian_kernel (slope m) g hg (x-c)
  dsimp [g] at hh
  rw [sub_add_cancel,zero_add] at hh
  exact hh

/-- Actual smooth Fourier-mode null space, with magnetic translation and
charged first-order differential equation imposed. It is a linear
subspace; no dimension assumption. -/
def modeKernel (m : ℕ) : Submodule ℂ (ℤ → ℝ → ℂ) where
  carrier := {u | (∀ k x, u k (x+1) = u (k-(m:ℤ)) x) ∧
      (∀ k x, HasDerivAt (u k) ((-(2*Real.pi*((m:ℝ)*x-(k:ℝ)))) • u k x) x)}
  zero_mem' := by
    constructor
    · simp
    · intro k x
      simpa using (hasDerivAt_const x (0:ℂ))
  add_mem' := by
    intro u v hu hv
    constructor
    · intro k x
      change u k (x+1)+v k (x+1)=u (k-(m:ℤ)) x+v (k-(m:ℤ)) x
      rw [hu.1,hv.1]
    · intro k x
      simpa [Pi.add_apply,smul_add] using (hu.2 k x).add (hv.2 k x)
  smul_mem' := by
    intro c u hu
    constructor
    · intro k x
      change c*u k (x+1)=c*u (k-(m:ℤ)) x
      rw [hu.1]
    · intro k x
      have hh := (hu.2 k x).const_smul c
      convert hh using 1
      simp [Pi.smul_apply]
      ring

def residueRead (m : ℕ) : modeKernel m →ₗ[ℂ] (Fin m→ℂ) where
  toFun u r := u.val r.val (center m r.val)
  map_add' u v := by rfl
  map_smul' c u := by rfl

/-- Exact upper count of the smooth charged mode null space:
the m residue samples determine every Fourier mode at all x. -/
theorem residueRead_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (residueRead m) := by
  intro u v he
  apply Subtype.ext
  funext k x
  let p := (modeEquiv m hm).symm k
  have hp : modeIndex m p = k := (modeEquiv m hm).apply_symm_apply k
  let r : Fin m := p.1
  let n : ℤ := p.2
  have hk : (r.val:ℤ)-(m:ℤ)*n=k := hp
  have hru := magnetic_translate_value (m:ℤ) (r.val:ℤ) n u.val u.property.1 (x+(n:ℝ))
  have hrv := magnetic_translate_value (m:ℤ) (r.val:ℤ) n v.val v.property.1 (x+(n:ℝ))
  rw [hk,add_sub_cancel_right] at hru hrv
  rw [hru,hrv,
    centered_mode_formula m hm (r.val:ℤ) _ (u.property.2 r.val),
    centered_mode_formula m hm (r.val:ℤ) _ (v.property.2 r.val)]
  have hr := congrFun he r
  exact congrArg _ hr

theorem charged_mode_finrank_le (m : ℕ) (hm : 0 < m) :
    Module.finrank ℂ (modeKernel m) ≤ m := by
  have h := LinearMap.finrank_le_finrank_of_injective (residueRead_injective m hm)
  simpa using h


/-- Every residue amplitude vector yields a smooth solution of the actual
mode ODE and magnetic translation. This is the inverse residue map. -/
theorem residueRead_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (residueRead m) := by
  intro v
  let e := modeEquiv m hm
  let u : ℤ → ℝ → ℂ := fun k x =>
    Real.exp (-(slope m/2)*(x-center m k)^2) • v (e.symm k).1
  have hshift (k : ℤ) : e.symm (k-(m:ℤ)) = ((e.symm k).1,(e.symm k).2+1) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change k-(m:ℤ) = modeIndex m ((e.symm k).1,(e.symm k).2+1)
    have he : modeIndex m (e.symm k) = k := e.apply_symm_apply k
    calc
      k-(m:ℤ) = modeIndex m (e.symm k)-(m:ℤ) := by rw [he]
      _ = _ := by unfold modeIndex; ring
  have hu : u ∈ modeKernel m := by
    constructor
    · intro k x
      unfold u
      rw [hshift]
      have hc : x+1-center m k = x-center m (k-(m:ℤ)) := by
        unfold center
        push_cast
        have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
      rw [hc]
    · intro k x
      have hh := (gaussian_is_kernel (slope m) (v (e.symm k).1) (x-center m k)).comp_sub_const x (center m k)
      rw [←affine_eq m hm k] at hh
      exact hh
  refine ⟨⟨u,hu⟩,?_⟩
  funext r
  have hr : e.symm (r.val:ℤ) = (r,0) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change (r.val:ℤ) = modeIndex m (r,0)
    simp [modeIndex]
  change u (r.val:ℤ) (center m r.val) = v r
  simp [u,hr]

/-- Exact complex dimension m of the smooth Fourier-mode solution space.
The remaining analytic inverse Fourier reconstruction into smooth sections
and closure in the magnetic Hilbert graph are not assumed by this equality. -/
theorem charged_mode_finrank (m : ℕ) (hm : 0 < m) :
    Module.finrank ℂ (modeKernel m) = m := by
  let e := LinearEquiv.ofBijective (residueRead m)
    ⟨residueRead_injective m hm,residueRead_surjective m hm⟩
  simpa using e.finrank_eq

end
end XuGap.MagneticLandauModeKernel947

#print axioms XuGap.MagneticLandauModeKernel947.affine_eq
#print axioms XuGap.MagneticLandauModeKernel947.centered_mode_formula
#print axioms XuGap.MagneticLandauModeKernel947.residueRead_injective
#print axioms XuGap.MagneticLandauModeKernel947.charged_mode_finrank_le

#print axioms XuGap.MagneticLandauModeKernel947.residueRead_surjective
#print axioms XuGap.MagneticLandauModeKernel947.charged_mode_finrank

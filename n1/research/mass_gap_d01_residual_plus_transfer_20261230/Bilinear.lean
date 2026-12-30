import MassLift.Resolve

/-! Pass varying coefficients through both slots of a bounded finite array. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Module
variable {ι J D : Type*} {l : Filter ι} {d : ℕ}
variable [AddCommGroup D] [Module ℂ D]

def linearize (f : D → ℂ) (h : ∀ v w : D, ∀ c : ℂ, f (c • v + w) = c * f v + f w) :
    D →ₗ[ℂ] ℂ where
  toFun := f
  map_add' v w := by simpa only [one_smul, one_mul] using h v w 1
  map_smul' c v := by
    have h0 : f 0 = 0 := by
      have he := h 0 0 1
      simp only [one_smul, add_zero, one_mul] at he
      exact (add_right_cancel (he.symm.trans (zero_add _).symm))
    simpa only [add_zero, h0] using h v 0 c

def bilinearize (f : D → D → ℂ)
    (a : ∀ v w : D, ∀ c : ℂ, ∀ u, f (c • v + w) u = c * f v u + f w u)
    (b : ∀ u v w : D, ∀ c : ℂ, f u (c • v + w) = c * f u v + f u w) :
    D →ₗ[ℂ] D →ₗ[ℂ] ℂ where
  toFun u := linearize _ (b u)
  map_add' v w := LinearMap.ext fun u =>
    map_add (linearize (fun z => f z u) (fun x y c => a x y c u)) v w
  map_smul' c v := LinearMap.ext fun u =>
    map_smul (linearize (fun z => f z u) (fun x y c' => a x y c' u)) c v

theorem bilinear_limit (e : Basis (Fin d) ℂ D) (F : ι → D →ₗ[ℂ] D →ₗ[ℂ] ℂ)
    (h : ∀ V W, ∃ a, Tendsto (fun i => F i V W) l (𝓝 a))
    {x z : ι → Fin d → ℂ} {y w : Fin d → ℂ}
    (hx : Tendsto x l (𝓝 y)) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => F i (e.equivFun.symm (x i)) (e.equivFun.symm (z i)) -
      F i (e.equivFun.symm y) (e.equivFun.symm w)) l (𝓝 0) := by
  choose a ha using h
  let G (v t : Fin d → ℂ) := ∑ j, t j * ∑ k, v k * a (e k) (e j)
  have one {u v : ι → Fin d → ℂ} {p q : Fin d → ℂ}
      (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 q)) :
      Tendsto (fun i => F i (e.equivFun.symm (u i)) (e.equivFun.symm (v i))) l
        (𝓝 (G p q)) := by
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    unfold G
    exact tendsto_finset_sum _ fun j _ => (tendsto_pi_nhds.1 hv j).mul
      (tendsto_finset_sum _ fun k _ =>
        (tendsto_pi_nhds.1 hu k).mul (ha (e k) (e j)))
  simpa only [sub_self] using
    (one hx hz).sub (one (p := y) (q := w) tendsto_const_nhds tendsto_const_nhds)

#print axioms MassLift.linearize
#print axioms MassLift.bilinearize
#print axioms MassLift.bilinear_limit

end MassLift
end

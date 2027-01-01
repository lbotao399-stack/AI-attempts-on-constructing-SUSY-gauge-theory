import TargetBareTransport.Words

/-! A pointwise identity before the product and the original expectation. Both summands of the wrapped test are kept. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

theorem target_value (X Y : RawArray p N Z) (m n : ℕ) :
    (X.Φ m n).comp X.b = (Y.Φ m n).comp Y.b := by
  apply (Pi.basisFun ℂ Field).ext
  intro l
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  funext x U
  rw [X.target,Y.target]

theorem site (h : IsBare X mix ι) (k : IsBare Y mix κ) (m n : ℕ) (r : X.R)
    (x : Lattice (N m n)) (U : GaugeField (N m n * 2)) :
    Y.Φ m n (relabel h k r) x U = X.Φ m n r x U := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  have t := DFunLike.congr_fun (target_value X Y m n) u
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at t
  rw [on_sum,map_add,map_add,t]
  simp only [Pi.add_apply,h.field,k.field]

theorem value (h : IsBare X mix ι) (k : IsBare Y mix κ)
    (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ) (w : Word X.R) :
    Y.value c β m n (words (relabel h k) w) = X.value c β m n w := by
  unfold RawArray.value
  simp only [words,List.map_map,Function.comp_def,X.parity,Y.parity,site h k]

end
end TargetBareTransport

#print axioms TargetBareTransport.target_value
#print axioms TargetBareTransport.site
#print axioms TargetBareTransport.value

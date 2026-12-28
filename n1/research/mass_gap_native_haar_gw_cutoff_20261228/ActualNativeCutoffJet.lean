import Mathlib
namespace XuGap.ActualNativeCutoffJet
noncomputable section
open scoped BigOperators
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- One actual transported shift and one cutoff multiplier. The
linear cutoff jet acts on the common unshifted vector; the product
error costs precisely h² times the second displacement moment.
For chart smoothing this is the valid local first-order commutator,
unlike commuting a double-cutoff identity through different mollifiers. -/
theorem operator_cutoff_jet_residual
    (D:V→L[ℂ]V) (A:Fin 4→V→L[ℂ]V)
    (u v:V) (r:Fin 4→ℝ) (h ℓ C G:ℝ)
    (hh:0≤h) (hℓ:0≤ℓ) (hC:0≤C) (_hG:0≤G)
    (hD:‖D‖≤C*h*ℓ) (hu:‖u-v‖≤h*ℓ*G)
    (hTaylor:‖D-∑ i:Fin 4,((h*r i:ℝ):ℂ) • A i‖≤C*h^2*ℓ^2):
    ‖D u-∑ i:Fin 4,((h*r i:ℝ):ℂ) • A i v‖≤
      C*h^2*ℓ^2*(G+‖v‖):=by
  let J:V→L[ℂ]V:=∑ i:Fin 4,((h*r i:ℝ):ℂ) • A i
  have hJ:J v=∑ i:Fin 4,((h*r i:ℝ):ℂ) • A i v:=by
    simp [J,ContinuousLinearMap.sum_apply]
  rw [←hJ]
  have he:D u-J v=D (u-v)+(D-J) v:=by
    rw [map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h1:‖D (u-v)‖≤(C*h*ℓ)*(h*ℓ*G):=
    (D.le_opNorm _).trans (mul_le_mul hD hu (norm_nonneg _) (by positivity))
  have h2:‖(D-J) v‖≤C*h^2*ℓ^2*‖v‖:=
    ((D-J).le_opNorm _).trans (mul_le_mul_of_nonneg_right hTaylor (norm_nonneg _))
  exact (add_le_add h1 h2).trans_eq (by ring)

#print axioms XuGap.ActualNativeCutoffJet.operator_cutoff_jet_residual
end
end XuGap.ActualNativeCutoffJet

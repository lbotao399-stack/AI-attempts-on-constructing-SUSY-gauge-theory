import Mathlib

namespace XuGap.MagneticLandauClosedRange947
open scoped NNReal

variable {H DA DB : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup DA] [NormedSpace ℂ DA]
  [NormedAddCommGroup DB] [NormedSpace ℂ DB] [CompleteSpace DB]
local notation "⟪" x ", " y "⟫" => @inner ℂ H _ x y

omit [CompleteSpace H] [CompleteSpace DB] in
/-- The oscillator core squared-energy floor extends to its graph closure,
when the actual compact smooth core is dense in the complete graph domain.
The embedding and differential evaluation are continuous in graph norm. -/
theorem graph_floor_of_dense_core
    (j B : DB →L[ℂ] H) (core : Set DB) (hd : Dense core)
    (g : ℝ) (hg : 0 < g)
    (hcore : ∀ v ∈ core, g^2*‖j v‖^2 ≤ ‖B v‖^2) :
    ∀ v, g*‖j v‖ ≤ ‖B v‖ := by
  have hclosed : IsClosed {v : DB | g^2*‖j v‖^2 ≤ ‖B v‖^2} := by
    apply isClosed_le <;> fun_prop
  intro v
  have hs : g^2*‖j v‖^2 ≤ ‖B v‖^2 := closure_minimal hcore hclosed (hd v)
  have hgn : 0 ≤ g*‖j v‖ := mul_nonneg hg.le (norm_nonneg _)
  nlinarith [norm_nonneg (B v)]

omit [CompleteSpace H] in
/-- The formal adjoint has closed range once the oscillator floor holds
on its graph domain. The displayed graph norm is the actual upper graph
norm bound (sqrt(||jv||²+||Bv||²) ≤ sum), not an assumption of boundedness
of the differential in the underlying Hilbert norm. -/
theorem graph_adjoint_range_closed
    (j B : DB →L[ℂ] H) (g : ℝ) (hg : 0 < g)
    (hgraph : ∀ v, ‖v‖ ≤ ‖j v‖+‖B v‖)
    (hfloor : ∀ v, g*‖j v‖ ≤ ‖B v‖) :
    IsClosed (LinearMap.range B.toLinearMap : Set H) := by
  let C : ℝ≥0 := ⟨1+g⁻¹, by positivity⟩
  have hC : AntilipschitzWith C B := by
    apply B.antilipschitz_of_bound
    intro v
    have hle : ‖j v‖ ≤ ‖B v‖/g := (le_div_iff₀ hg).mpr
      (by simpa [mul_comm] using hfloor v)
    calc
      ‖v‖ ≤ ‖j v‖+‖B v‖ := hgraph v
      _ ≤ ‖B v‖/g+‖B v‖ := add_le_add_right hle _
      _ = (C:ℝ)*‖B v‖ := by dsimp [C]; rw [div_eq_mul_inv]; ring
  exact hC.isClosed_range B.uniformContinuous

/-- Actual scalar Landau complement donor: closed adjoint range plus the
maximal adjoint domain relation range(B)^⊥ = ker(A) imply every vector
orthogonal to the kernel lies in range(B). Its preimage has ||v||≤||u||/g;
the true adjoint form and Cauchy–Schwarz then give the same floor for A
on the orthogonal complement. No Rellich or minmax. -/
theorem graph_oscillator_complement_floor
    (jA A : DA →L[ℂ] H) (jB B : DB →L[ℂ] H)
    (K : Submodule ℂ H) (g : ℝ) (hg : 0 < g)
    (hgraph : ∀ v, ‖v‖ ≤ ‖jB v‖+‖B v‖)
    (hfloor : ∀ v, g*‖jB v‖ ≤ ‖B v‖)
    (hmax : (LinearMap.range B.toLinearMap)ᗮ = K)
    (hadj : ∀ u v, ⟪A u,jB v⟫ = ⟪jA u,B v⟫)
    (u : DA) (hu : jA u ∈ Kᗮ) :
    g*‖jA u‖ ≤ ‖A u‖ := by
  have hc := graph_adjoint_range_closed jB B g hg hgraph hfloor
  have he : Kᗮ = LinearMap.range B.toLinearMap := by
    rw [←hmax,Submodule.orthogonal_orthogonal_eq_closure,
      hc.submodule_topologicalClosure_eq]
  rw [he] at hu
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp hu
  change B v = jA u at hv
  have hprod : ‖jA u‖^2 ≤ ‖A u‖*‖jB v‖ := by
    calc
      _ = ‖⟪jA u,jA u⟫‖ := by
        rw [inner_self_eq_norm_sq_to_K,norm_pow]
        simp
      _ = ‖⟪A u,jB v⟫‖ := by rw [hadj,hv]
      _ ≤ _ := norm_inner_le_norm _ _
  have hf := hfloor v
  rw [hv] at hf
  have h1 := mul_le_mul_of_nonneg_left hprod hg.le
  have h2 := mul_le_mul_of_nonneg_left hf (norm_nonneg (A u))
  have hsq : g*‖jA u‖^2 ≤ ‖A u‖*‖jA u‖ := by nlinarith only [h1,h2]
  by_cases hzero : ‖jA u‖ = 0
  · simp [hzero]
  · have hp : 0 < ‖jA u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    by_contra! hh
    have hprod := mul_pos (sub_pos.mpr hh) hp
    nlinarith only [hsq,hprod]

end XuGap.MagneticLandauClosedRange947

#print axioms XuGap.MagneticLandauClosedRange947.graph_floor_of_dense_core
#print axioms XuGap.MagneticLandauClosedRange947.graph_adjoint_range_closed
#print axioms XuGap.MagneticLandauClosedRange947.graph_oscillator_complement_floor

import TotalJets.Translation
import TotalJets.Color
import TotalJets.Leibniz
import LatticeGap.Checks.Dim

/-! # Cancellation of the connection on the invariant germs -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {a : Fin 3}
variable {w : R4 → Fin 3 → ℂ}

/-! The adjoint connection term in both types of generator. -/

theorem connection_image (Φ : Smooth) (x : R4) (u : Fin 3 → ℂ) (l : Letter) (a : Fin 3) :
    atPoint Φ x (connection u (l,a)) =
      ∑ c, u c • ∑ b, (skew c a b : ℂ) • atLetter Φ x (l,b) := by
  simp only [connection, spin, map_sum, map_smul, atPoint_letter]

theorem connection_curv (Φ : Smooth) (x : R4) (u : Fin 3 → ℂ) (ds : List (Fin 4))
    (ρ σ : Fin 4) (a : Fin 3) :
    atPoint Φ x (connection u (.curv ds ρ σ,a)) =
      algebraMap ℂ (Grassmann Φ.size) (cross u (Φ.covs ds (Φ.curvature ρ σ) x) a) := by
  rw [connection_image, ← skew_cross]
  simp only [atLetter, map_sum, map_mul, Algebra.smul_def]

theorem connection_gluino (Φ : Smooth) (x : R4) (u : Fin 3 → ℂ) (ds : List (Fin 4))
    (α : Fin 4) (a : Fin 3) :
    atPoint Φ x (connection u (.gluino ds α,a)) =
      ExteriorAlgebra.ι ℂ (fun k => cross u (Φ.covs ds (Φ.ψ k α) x) a) := by
  rw [connection_image]
  simp only [atLetter, ← map_smul, ← map_sum]
  congr 1
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, skew_cross]

/-! The ordinary derivative of a raw field is its covariant jet minus the infinitesimal turn. -/

def bare (μ : Fin 4) (u : Fin 3 → ℂ) (p : Factor) : Raw :=
  FreeAlgebra.ι ℂ (prolong μ p) - connection u p

theorem bare_eval (μ : Fin 4) (u : Fin 3 → ℂ) (P : Raw) :
    extend (bare μ u) P = total μ P - extend (connection u) P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp [total, extend_scalar]
  | grade1 p => simp only [extend_generator, total_generator, bare]
  | add P Q h g => simp only [map_add, h, g]; abel
  | mul P Q h g => simp only [extend_mul, total_mul, h, g, mul_sub, sub_mul]; abel

theorem bare_curv (Φ : Smooth) (x : R4) (μ : Fin 4) (ds : List (Fin 4)) (ρ σ : Fin 4) (a : Fin 3) :
    atPoint Φ x (bare μ (Φ.pot μ x) (.curv ds ρ σ, a)) =
      algebraMap ℂ (Grassmann Φ.size) (partialD μ (Φ.covs ds (Φ.curvature ρ σ)) x a) := by
  rw [bare, map_sub, connection_curv, atPoint_letter]
  simp only [prolong, Letter.der, atLetter, ← map_sub]
  apply congrArg
  change (partialD μ (Φ.covs ds (Φ.curvature ρ σ)) x a + _) - _ = _
  exact add_sub_cancel_right _ _

theorem bare_gluino (Φ : Smooth) (x : R4) (μ : Fin 4) (ds : List (Fin 4)) (α : Fin 4) (a : Fin 3) :
    atPoint Φ x (bare μ (Φ.pot μ x) (.gluino ds α, a)) =
      ExteriorAlgebra.ι ℂ (fun k => partialD μ (Φ.covs ds (Φ.ψ k α)) x a) := by
  rw [bare, map_sub, connection_gluino, atPoint_letter]
  simp only [prolong, Letter.der, atLetter, ← map_sub]
  apply congrArg
  funext k
  change (partialD μ (Φ.covs ds (Φ.ψ k α)) x a + _) - _ = _
  exact add_sub_cancel_right _ _

theorem letter_flow (Φ : Smooth) (μ : Fin 4) (x : R4) (p : Factor) :
    Flow x (direction μ) (fun y => atPoint Φ y (FreeAlgebra.ι ℂ p))
      (atPoint Φ x (bare μ (Φ.pot μ x) p)) := by
  simp only [atPoint_letter]
  obtain ⟨_ | _, a⟩ := p
  · rename_i ds ρ σ
    rw [bare_curv]
    exact scalar_flow _ μ x a (covs_smooth Φ ds (curvature_smooth Φ ρ σ))
  rename_i ds α
  rw [bare_gluino]
  exact spinor_flow μ x a _ (fun k => covs_smooth Φ ds (Φ.ψ_smooth k α))

theorem invariant_flow (Φ : Smooth) (μ : Fin 4) (x : R4) (h : P ∈ polyDim n) :
    Flow x (direction μ) (fun y => atPoint Φ y P) (atPoint Φ x (total μ P)) := by
  have d := lift_flow (atPoint Φ) _ (letter_flow Φ μ x) P
  rwa [bare_eval, connection_zero _ h, sub_zero] at d

/-! The family of all smooth germs separates the actual labels. -/

variable {V W W' : Label}


def germ (Φ : Smooth) (x : R4) : Label →ₗ[ℂ] Grassmann Φ.size :=
  (center Φ x).eval.comp labels.subtype

theorem germ_rep (Φ : Smooth) (x : R4) (h : V.1 = classicalZero.mkQ P) :
    germ Φ x V = atPoint Φ x P := by
  change (center Φ x).eval V.1 = _
  rw [h]
  exact atPoint_center Φ x P

theorem germ_origin (Φ : Smooth) (V : Label) : germ Φ 0 V = Φ.eval V.1 := by
  obtain ⟨P,h⟩ := exists_raw V
  rw [germ_rep Φ 0 h, h, atPoint_origin]
  rfl

theorem germ_zero (h : ∀ Φ : Smooth, germ Φ 0 V = 0) : V = 0 := by
  obtain ⟨P,hP⟩ := exists_raw V
  apply Subtype.ext
  change V.1 = 0
  rw [hP, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (Submodule.mem_iInf _).mpr (fun Φ => ?_)
  exact LinearMap.mem_ker.mpr (show Φ.value P = 0 by
    rw [← atPoint_origin, ← germ_rep Φ 0 hP, h])

theorem germ_ext (h : ∀ Φ : Smooth, germ Φ 0 V = germ Φ 0 W) : V = W := by
  apply sub_eq_zero.mp
  exact germ_zero (fun Φ => by rw [map_sub, h, sub_self])

def labelAt (P : Raw) (h : P ∈ polyDim n) : Label :=
  ⟨classicalZero.mkQ P, labelsUpTo_le n (Submodule.mem_map.mpr ⟨P, h, rfl⟩)⟩

theorem labelAt_mem (h : P ∈ polyDim n) : labelAt P h ∈ Label.dim n :=
  Submodule.mem_map.mpr ⟨P,h,rfl⟩

theorem label_rep (V : Label) : ∃ n P, ∃ h : P ∈ polyDim n, V = labelAt P h := by
  obtain ⟨m, hm⟩ := label_exists_dim V
  obtain ⟨P,hP,e⟩ := hm
  exact ⟨m,P,hP,Subtype.ext e.symm⟩

#print axioms TotalJets.connection_image
#print axioms TotalJets.connection_curv
#print axioms TotalJets.connection_gluino
#print axioms TotalJets.bare
#print axioms TotalJets.bare_eval
#print axioms TotalJets.bare_curv
#print axioms TotalJets.bare_gluino
#print axioms TotalJets.letter_flow
#print axioms TotalJets.invariant_flow
#print axioms TotalJets.germ
#print axioms TotalJets.germ_rep
#print axioms TotalJets.germ_origin
#print axioms TotalJets.germ_zero
#print axioms TotalJets.germ_ext
#print axioms TotalJets.labelAt
#print axioms TotalJets.labelAt_mem
#print axioms TotalJets.label_rep

end TotalJets
end

import TotalJets.Covariant
import TotalJets.Leibniz
import DerivativeFields.Reflections

/-! # Four total derivatives of classical labels -/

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

/-! The total derivative on the actual quotient, without choosing coordinates on its jets. -/

variable {V W W' : Label}


def Differentiates (μ : Fin 4) (V W : Label) : Prop :=
  ∀ Φ x, Flow x (direction μ) (fun y => germ Φ y V) (germ Φ x W)

theorem Differentiates.unique (h : Differentiates μ V W) (g : Differentiates μ V W') :
    W = W' :=
  germ_ext fun Φ => (h Φ 0).unique (g Φ 0)

theorem differentiates_rep (μ : Fin 4) (h : P ∈ polyDim n)
    (e : V.1 = classicalZero.mkQ P) :
    Differentiates μ V (labelAt (total μ P) (total_poly μ h)) := by
  intro Φ x
  have a : (labelAt (total μ P) (total_poly μ h)).1 = classicalZero.mkQ (total μ P) := rfl
  simp only [germ_rep _ _ e, germ_rep _ _ a]
  exact invariant_flow Φ μ x h

theorem total_exists (μ : Fin 4) (V : Label) : ∃ W, Differentiates μ V W := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  exact ⟨_,differentiates_rep μ h rfl⟩

def derivLabel (μ : Fin 4) : Module.End ℂ Label where
  toFun V := (total_exists μ V).choose
  map_add' V W := by
    apply (total_exists μ (V + W)).choose_spec.unique
    intro Φ x
    simp only [map_add]
    exact ((total_exists μ V).choose_spec Φ x).add ((total_exists μ W).choose_spec Φ x)
  map_smul' c V := by
    apply (total_exists μ (c • V)).choose_spec.unique
    intro Φ x
    simp only [map_smul, RingHom.id_apply]
    exact ((total_exists μ V).choose_spec Φ x).map (c • LinearMap.id)

theorem deriv_germ (μ : Fin 4) (V : Label) : Differentiates μ V (derivLabel μ V) :=
  (total_exists μ V).choose_spec

theorem deriv_rep (μ : Fin 4) (h : P ∈ polyDim n) (e : V.1 = classicalZero.mkQ P) :
    (derivLabel μ V).1 = classicalZero.mkQ (total μ P) := by
  rw [(deriv_germ μ V).unique (differentiates_rep μ h e)]
  rfl

theorem deriv_mem (μ : Fin 4) (h : V ∈ Label.dim n) :
    derivLabel μ V ∈ Label.dim (n+2) := by
  obtain ⟨P,hP,e⟩ := h
  exact Submodule.mem_map.mpr ⟨total μ P,total_poly μ hP,(deriv_rep μ hP e.symm).symm⟩

/-! Commutativity follows from the same translated smooth germ in both orders. -/

variable {V W W' : Label}


theorem fixed_second {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U → ℂ}
    (s : ContDiff ℝ ∞ z) (x v w : U) :
    fderiv ℝ (fun y => fderiv ℝ z y w) x v = fderiv ℝ (fderiv ℝ z) x v w := by
  have h : ContDiff ℝ ∞ (fderiv ℝ z) := s.fderiv_right (by simp)
  have d := fderiv_clm_apply (h.differentiable (by simp) x)
    (show DifferentiableAt ℝ (fun _ => w) x from differentiableAt_const _)
  rw [d]
  simp

theorem exchange {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U → ℂ}
    (s : ContDiff ℝ ∞ z) (x v w : U) :
    fderiv ℝ (fun y => fderiv ℝ z y w) x v =
      fderiv ℝ (fun y => fderiv ℝ z y v) x w := by
  rw [fixed_second s, fixed_second s]
  exact (s.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq v w

theorem germ_scalar (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size)) (V : Label)
    (μ : Fin 4) (x : R4) :
    L (germ Φ x (derivLabel μ V)) = fderiv ℝ (fun y => L (germ Φ y V)) x (direction μ) :=
  ((deriv_germ μ V Φ x).scalar L).2.symm

theorem deriv_comm (μ ν : Fin 4) (V : Label) :
    derivLabel μ (derivLabel ν V) = derivLabel ν (derivLabel μ V) := by
  apply germ_ext
  intro Φ
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub]
  simp only [germ_scalar]
  exact sub_eq_zero.mpr (exchange ((deriv_germ μ V Φ 0).scalar L).1 _ _ _)

/-! Match the four lattice axes with the Euclidean derivative convention. -/

variable {V W W' : Label}


open DerivativeFields

theorem deriv_par (μ : Fin 4) (V : Label) :
    derivLabel μ (lpar V) = lpar (derivLabel μ V) := by
  obtain ⟨n,P,hP,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [deriv_rep μ (par_dim hP) (lpar_mk _ _ rfl),
      lpar_mk _ _ (deriv_rep μ hP rfl), total_par]

theorem deriv_refl (μ ν : Fin 4) (V : Label) :
    derivLabel μ (lrefl ν V) = (dirSign ν μ : ℂ) • lrefl ν (derivLabel μ V) := by
  obtain ⟨n,P,hP,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [deriv_rep μ (refl_dim ν hP) (lrefl_mk ν _ _ rfl), total_refl, map_smul]
  exact (congrArg ((dirSign ν μ : ℂ) • ·) (lrefl_mk ν _ _ (deriv_rep μ hP rfl))).symm

/-- Euclidean axis zero is lattice axis three. -/
def D (μ : Fin 4) : Module.End ℂ Label := derivLabel (μ - 1)

theorem D_level (μ : Fin 4) : Raises (D μ) := fun _ _ h => deriv_mem _ h

theorem D_axial (μ : Fin 4) : Axial μ (D μ) := by
  refine ⟨fun a V => ?_, deriv_par _⟩
  have e : eps μ a = (dirSign a (μ-1) : ℂ) := by rw [eps, sign_cons]; simp [sign]
  rw [e]
  exact deriv_refl _ _ _

#print axioms TotalJets.Differentiates
#print axioms TotalJets.Differentiates.unique
#print axioms TotalJets.differentiates_rep
#print axioms TotalJets.total_exists
#print axioms TotalJets.derivLabel
#print axioms TotalJets.deriv_germ
#print axioms TotalJets.deriv_rep
#print axioms TotalJets.deriv_mem
#print axioms TotalJets.fixed_second
#print axioms TotalJets.exchange
#print axioms TotalJets.germ_scalar
#print axioms TotalJets.deriv_comm
#print axioms TotalJets.deriv_par
#print axioms TotalJets.deriv_refl
#print axioms TotalJets.D
#print axioms TotalJets.D_level
#print axioms TotalJets.D_axial

end TotalJets
end

import ChargeLimit.RankDimension
import ChargeLimit.VacuumProjection

/-! The squared length of a compact invariant projection is exactly
the scalar infimum, even without an ergodic decomposition, a spectral
assumption or a bound on the dimension of the fixed space. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T) {v : Formal}

lemma projection_closure (hv : v ∈ compactSums) :
    (project W (evaluation (kinBase W) v) : T.H) ∈ closure
      {x | ∃ d ∈ compactSums ⊓ differences, evaluation (kinBase W) (v-d) = x} := by
  let M := compactSums ⊓ differences
  apply (translations W).P_closure (a:=far)
  · rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he,rfl⟩ a b _ _ hab
    refine ⟨(a:ℂ) • d + (b:ℂ) • e,M.add_mem (M.smul_mem _ hd) (M.smul_mem _ he),?_⟩
    have h : (a:ℂ) + (b:ℂ) = 1 := by exact_mod_cast hab
    rw [← Complex.coe_smul,← Complex.coe_smul,← map_smul,← map_smul,← map_add,
      smul_sub,smul_sub,sub_add_sub_comm,← add_smul,h,one_smul]
  intro b
  refine Eventually.of_forall fun t => ?_
  let a := far t+b
  refine ⟨v - motion a 1 v,⟨compactSums.sub_mem hv (compact_motion _ _ hv),?_⟩,?_⟩
  · rw [← neg_sub]
    exact differences.neg_mem (Submodule.subset_span ⟨a,v,rfl⟩)
  rw [sub_sub_cancel,Realization.move]
  rfl

theorem projection_glb (hv : v ∈ compactSums) :
    IsGLB (costs (vacuumNumber (kinBase W)) v) (‖project W (evaluation (kinBase W) v)‖^2) := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    rw [square_eval W,map_sub]
    have hb := pow_le_pow_left₀ (norm_nonneg _) ((translations W).P_bound
      (evaluation (kinBase W) (v-d))) 2
    rw [← show project W = (translations W).P from rfl,map_sub,map_sub,
      differences_zero W hd.2,sub_zero] at hb
    exact hb
  intro C hC
  have he := closure_minimal (t:={x : T.H | C ≤ ‖x‖^2}) (s:=
    {x | ∃ d ∈ compactSums ⊓ differences, evaluation (kinBase W) (v-d) = x})
    (by
      rintro _ ⟨d,hd,rfl⟩
      exact hC ⟨d,hd,(square_eval W _).symm⟩)
    (isClosed_le continuous_const (continuous_norm.pow 2))
  exact he (projection_closure W hv)

theorem projection_cost (hv : v ∈ compactSums) :
    fixedSquare (vacuumNumber (kinBase W)) v = ‖project W (evaluation (kinBase W) v)‖^2 :=
  (projection_glb W hv).csInf_eq ⟨_,0,Submodule.zero_mem _,rfl⟩

theorem projection_zero (hv : v ∈ compactSums) :
    Vanishes (vacuumNumber (kinBase W)) v ↔ project W (evaluation (kinBase W) v) = 0 := by
  refine ⟨vanishes_zero W,?_⟩
  intro hz ε hε
  have hh := projection_glb W hv
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  obtain ⟨_,⟨d,hd,rfl⟩,he⟩ := hh.exists_between hε
  exact ⟨_,hd,he.2⟩

end ChargeLimit.Vacua

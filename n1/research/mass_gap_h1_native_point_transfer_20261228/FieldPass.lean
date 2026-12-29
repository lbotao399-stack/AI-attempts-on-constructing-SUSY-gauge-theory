import D4Bridge.ProbePath
import D4Bridge.PivotPass

/-! Analytic lifts of a physical spin path exist on every vector. Each proof uses finite support in the given tensor basis. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def pathDomain (U : ℝ → Module.End ℂ V) : Submodule ℂ V where
  carrier := {v | ∃ f : ℂ → V, probeEntire f ∧ ∀ r : ℝ, f r = U r v}
  zero_mem' := ⟨fun _ => 0,fun p => differentiable_const _,fun _ => (map_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨f,hf,kf⟩ ⟨g,hg,kg⟩
    exact ⟨_,hf.add hg,fun r => by simp only [kf,kg,map_add]⟩
  smul_mem' := by
    rintro c x ⟨f,hf,kf⟩
    exact ⟨_,hf.smul (differentiable_const c),fun r => by simp only [kf,map_smul]⟩

theorem lift_paths (U : ℝ → Module.End ℂ V) (h : ∀ v, v ∈ pathDomain U) :
    ∃ A : ℂ → Module.End ℂ V, (∀ v, probeEntire (fun z => A z v)) ∧
      ∀ t : ℝ, A t = U t := by
  change ∀ v, ∃ f : ℂ → V, probeEntire f ∧ ∀ r : ℝ, f r = U r v at h
  choose f e r using h
  let A (z : ℂ) : Module.End ℂ V :=
    { toFun := fun v => f v z
      map_add' := fun x y => congrFun ((e _).unique ((e x).add (e y))
        (fun t => by simp only [r,map_add])) z
      map_smul' := fun c x => congrFun ((e _).unique ((e x).smul (differentiable_const c))
        (fun t => by simp only [r,map_smul])) z }
  exact ⟨A,e,fun t => LinearMap.ext fun x => r x t⟩

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {τ : Type}
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {K : TensorBasis V} (D : TensorLaw P K)

include D in
theorem tensor_paths {L M : ℂ → Module.End ℂ WeylPair} {g : ℝ → Λ}
    (a : spinEntire L) (b : spinEntire M)
    (e : ∀ t : ℝ, L t = B.matrix (g t))
    (f : ∀ t : ℝ, M t = dottedMap (B.matrix (g t))) :
    ∃ A : ℂ → Module.End ℂ V, (∀ v, probeEntire (fun z => A z v)) ∧
      ∀ t : ℝ, A t = R.act (g t) := by
  apply lift_paths (fun t => R.act (g t))
  intro v
  let S := pathDomain (fun t => R.act (g t))
  have hk (k : K.L.copy) : ⊤ ≤ S.comap (K.inject k) := by
    rw [← spinPair_span (K.L.undotted k) (K.L.dotted k)]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨_,(pure_entire a b _ _ x y).linear (K.inject k),fun t => by
      simp only [e,f,D.turn]⟩
  change v ∈ S
  rw [← K.decompose v]
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  rw [← K.inject_unit]
  exact hk i.1 (show Pi.basisFun ℂ _ i.2 ∈ (⊤ : Submodule ℂ (K.space i.1)) from Submodule.mem_top)
end

#print axioms XuGap.NativeSchwartz.pathDomain
#print axioms XuGap.NativeSchwartz.lift_paths
#print axioms XuGap.NativeSchwartz.tensor_paths
end XuGap.NativeSchwartz

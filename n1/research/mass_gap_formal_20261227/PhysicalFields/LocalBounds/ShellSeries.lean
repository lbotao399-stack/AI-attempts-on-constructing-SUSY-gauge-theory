import LocalBounds.ShellSection
/-! Wilson input only for a single shell test, a single shell field
and one central insertion. The finite list may depend on that triple
but is chosen before the radius and the spectator. -/
noncomputable section
open Filter Topology Set TensorProduct
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups TensorProduct
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {U V W I : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {R : RotationFields V} {F : RotationTests U} {A : SL2 →* (V ≃ₗ[ℂ] V)}

variable {L : shellReadings U V I} {P : Separated I V}

def Compose.shellSeries (P : Separated I V) (L : shellReadings U V I) : Prop :=
  ∀ h x O, ∃ (m : ℕ) (a : Fin m → V) (c : Fin m → ℕ → ℂ),
    ∀ j, Tendsto (fun n => L n h x O j - ∑ i, c i n * P.eval j (a i)) atTop (𝓝 0)

def Compose.finiteShell (P : Separated I V) (X : ℕ → I → ℂ) : Prop :=
  ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
    ∀ j, Tendsto (fun n => X n j - P.eval j (Y n)) atTop (𝓝 0)

theorem Compose.finite_shell_add {X Y : ℕ → I → ℂ}
    (a : finiteShell P X) (b : finiteShell P Y) :
    finiteShell P (fun n i => X n i + Y n i) := by
  obtain ⟨E,hE,f,df⟩ := a
  obtain ⟨G,hG,g,dg⟩ := b
  letI := hE
  letI := hG
  refine ⟨E ⊔ G,inferInstance,fun n => ⟨(f n:V) + g n,
    Submodule.mem_sup.mpr ⟨_,(f n).property,_,(g n).property,rfl⟩⟩,?_⟩
  intro j
  have t := (df j).add (dg j)
  rw [zero_add] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  simp only [map_add]
  abel

theorem Compose.shell_series_pair (parts : shellByParts R F L) (series : shellSeries P L)
    (h : U) (x O : V) :
    finiteShell P (fun n j => shellProbe R F L n (shellPair R F h x) O j) := by
  obtain ⟨m,a,c,rem⟩ := series h x O
  let S := Submodule.span ℂ (Set.range a)
  refine ⟨S,FiniteDimensional.span_of_finite ℂ (Set.finite_range a),
    fun n => ⟨∑ i, c i n • a i,S.sum_mem fun i _ =>
      S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))⟩,?_⟩
  intro j
  refine (rem j).congr' ?_
  filter_upwards [shell_probe_pair parts h x O j] with n hn
  simp only [hn,map_sum,map_smul,smul_eq_mul]

theorem Compose.shell_series_all (parts : shellByParts R F L) (series : shellSeries P L)
    (w : shellTensor R F) (O : V) :
    finiteShell P (fun n j => shellProbe R F L n w O j) := by
  refine shell_induction (fun w => finiteShell P (fun n j => shellProbe R F L n w O j))
    ?_ (fun h x => shell_series_pair parts series h x O) ?_ w
  · refine ⟨⊥,inferInstance,fun _ => 0,?_⟩
    intro j
    simp
  · intro u v a b
    simpa only [map_add,LinearMap.add_apply,Pi.add_apply] using finite_shell_add a b

#print axioms XuGap.Compose.finite_shell_add
#print axioms XuGap.Compose.shell_series_pair
#print axioms XuGap.Compose.shell_series_all
end XuGap

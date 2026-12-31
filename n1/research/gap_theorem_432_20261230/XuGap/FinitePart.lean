import XuGap.PointMultiplet

/-!
# One finite part for all coefficients, Xu Appendix B.3

The lower endpoint is exp(-t). Extend the ordinary limit at +∞
linearly on scalar functions. Vector values are characterized by all
continuous linear tests. This gives a unique value on a finite Wilson
sum plus a norm-convergent remainder, with no boundedness assumption
on the separate scalar coefficients.
-/

open Filter Topology

noncomputable section

namespace XuGap

def convergentScalars : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∃ z, Tendsto f atTop (𝓝 z)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, hx.add hy⟩
  smul_mem' := by
    rintro c f ⟨z, hz⟩
    exact ⟨c • z, hz.const_smul c⟩

theorem convergentScalars.limit (f : convergentScalars) :
    ∃ z, Tendsto (f : ℝ → ℂ) atTop (𝓝 z) := f.property

def ordinaryLimit : convergentScalars →ₗ[ℂ] ℂ where
  toFun f := (convergentScalars.limit f).choose
  map_add' f g := tendsto_nhds_unique (convergentScalars.limit (f+g)).choose_spec
    ((convergentScalars.limit f).choose_spec.add (convergentScalars.limit g).choose_spec)
  map_smul' c f := tendsto_nhds_unique (convergentScalars.limit (c • f)).choose_spec
    ((convergentScalars.limit f).choose_spec.const_smul c)

structure FinitePart where
  value : (ℝ → ℂ) →ₗ[ℂ] ℂ
  limit : ∀ {f : ℝ → ℂ} {z : ℂ}, Tendsto f atTop (𝓝 z) → value f = z

theorem FinitePart.exists_extension : Nonempty FinitePart := by
  obtain ⟨F, hF⟩ := ordinaryLimit.exists_extend
  refine ⟨⟨F, ?_⟩⟩
  intro f z hf
  let u : convergentScalars := ⟨f, ⟨z, hf⟩⟩
  have h : F f = ordinaryLimit u := LinearMap.congr_fun hF u
  exact h.trans (tendsto_nhds_unique (convergentScalars.limit u).choose_spec hf)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {F : FinitePart}
  {x y : ℝ → E} {v w : E}

def FinitePart.HasValue (F : FinitePart) (x : ℝ → E) (v : E) :=
  ∀ l : E →L[ℂ] ℂ, F.value (fun t => l (x t)) = l v

theorem FinitePart.of_limit (F : FinitePart) (h : Tendsto x atTop (𝓝 v)) :
    F.HasValue x v := fun l => F.limit ((l.continuous.tendsto v).comp h)

theorem FinitePart.constant (F : FinitePart) (v : E) :
    F.HasValue (fun _ => v) v := F.of_limit tendsto_const_nhds

theorem FinitePart.HasValue.unique (a : F.HasValue x v) (b : F.HasValue x w) : v = w :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr (fun l => (a l).symm.trans (b l))

theorem FinitePart.HasValue.add (a : F.HasValue x v) (b : F.HasValue y w) :
    F.HasValue (fun t => x t + y t) (v+w) := by
  intro l
  simp only [map_add]
  exact (F.value.map_add (fun t => l (x t)) (fun t => l (y t))).trans
    (congrArg₂ (· + ·) (a l) (b l))

theorem FinitePart.HasValue.map (a : F.HasValue x v) (L : E →L[ℂ] H) :
    F.HasValue (fun t => L (x t)) (L v) := fun l => a (l.comp L)

theorem FinitePart.HasValue.smul (a : F.HasValue x v) (c : ℂ) :
    F.HasValue (fun t => c • x t) (c • v) :=
  a.map (c • ContinuousLinearMap.id ℂ E)

theorem FinitePart.coefficient (F : FinitePart) (c : ℝ → ℂ) (v : E) :
    F.HasValue (fun t => c t • v) (F.value c • v) := by
  intro l
  simp only [map_smul, smul_eq_mul]
  have h := F.value.map_smul (l v) c
  simpa only [Pi.smul_def, smul_eq_mul, mul_comm] using h

theorem FinitePart.expansion (F : FinitePart) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ → ℂ) (A : ι → E) :
    F.HasValue (fun t => ∑ i ∈ s, c i t • A i) (∑ i ∈ s, F.value (c i) • A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using F.constant (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (F.coefficient (c i) (A i)).add ih

theorem FinitePart.wilson (F : FinitePart) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ → ℂ) (A : ι → E) (h : Tendsto x atTop (𝓝 v)) :
    F.HasValue (fun t => (∑ i ∈ s, c i t • A i) + x t)
      ((∑ i ∈ s, F.value (c i) • A i) + v) :=
  (F.expansion s c A).add (F.of_limit h)

end XuGap

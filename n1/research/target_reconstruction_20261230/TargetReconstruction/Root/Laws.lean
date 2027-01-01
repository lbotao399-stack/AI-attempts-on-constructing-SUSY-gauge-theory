import TargetReconstruction.Root.Nodes
import TargetReconstruction.Derivative

namespace TargetReconstruction
open Complex MeasureTheory Paper
noncomputable section

namespace Laws

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}
  {hT : Wightman o T} {b : ℕ → V}

/-- At a fixed test function the operator depends linearly on the label. -/
def op (h : Wightman o T) (f : Test) : V →ₗ[ℂ] Module.End ℂ T.domain where
  toFun v := T.field v f
  map_add' v w := by
    apply LinearMap.ext
    intro ψ
    simpa using h.linear_label 1 v w f ψ
  map_smul' z v := by
    apply LinearMap.ext
    intro ψ
    have hz : T.field 0 f ψ = 0 := by simpa using h.linear_label 1 0 0 f ψ
    simpa [hz] using h.linear_label z v 0 f ψ

/-- A two-term field identity passes to almost every sector. -/
theorem pair (dec : Decomposes o T hT P F) (u v : V) (D : Test →L[ℂ] Test)
    (h : ∀ f, op hT f u = op hT (D f) v) :
    ∀ᵐ s ∂P, ∀ f, op (dec.wightman s) f u = op (dec.wightman s) (D f) v := by
  have eqn (U : Theory V) (hU : Wightman o U) (f : Test) (ψ : U.domain) :
      (∑ i : Fin 2, U.field (![u, -v] i) (![ContinuousLinearMap.id ℂ Test, D] i f) ψ) =
        (op hU f u - op hU (D f) v) ψ := by
    rw [Fin.sum_univ_two]
    change op hU f u ψ + op hU (D f) (-v) ψ = _
    rw [map_neg, sub_eq_add_neg]
    rfl
  have hp := dec.equation 2 ![u, -v] ![ContinuousLinearMap.id ℂ Test, D]
    (fun f ψ => by rw [eqn T hT, h f, sub_self]; rfl)
  filter_upwards [hp] with s hs
  intro f
  apply sub_eq_zero.mp
  exact LinearMap.ext fun ψ => (eqn _ (dec.wightman s) f ψ).symm.trans (hs f ψ)

/-- Linearity extends the simultaneous identities on the countable generators to every label. -/
theorem transfer (dec : Decomposes o T hT P F) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (A B : V →ₗ[ℂ] V) (D : Test →L[ℂ] Test)
    (h : ∀ v f, op hT f (A v) = op hT (D f) (B v)) :
    ∀ᵐ s ∂P, ∀ v f, op (dec.wightman s) f (A v) = op (dec.wightman s) (D f) (B v) := by
  have hg : ∀ᵐ s ∂P, ∀ n f, op (dec.wightman s) f (A (b n)) =
      op (dec.wightman s) (D f) (B (b n)) :=
    ae_all_iff.mpr fun n => pair dec _ _ D (h (b n))
  filter_upwards [hg] with s hs
  intro v f
  have he : (op (dec.wightman s) f).comp A = (op (dec.wightman s) (D f)).comp B :=
    LinearMap.ext_on_range hb fun n => hs n f
  exact DFunLike.congr_fun he v

/-- Projecting onto the common kernel transfers every vanishing field on one set of full measure. -/
theorem kernel (dec : Decomposes o T hT P F) (hb : Submodule.span ℂ (Set.range b) = ⊤) :
    ∀ᵐ s ∂P, ∀ v, (∀ f, op hT f v = 0) → ∀ f, op (dec.wightman s) f v = 0 := by
  let K := ⨅ f, LinearMap.ker (op hT f)
  obtain ⟨r, hr⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hz : ∀ v f, op hT f ((K.subtype.comp r) v) = 0 :=
    fun v f => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (r v).property f)
  have hp := transfer dec hb (K.subtype.comp r) 0 (ContinuousLinearMap.id ℂ Test)
    (fun v f => by rw [hz, LinearMap.zero_apply, map_zero])
  filter_upwards [hp] with s hs
  intro v hv f
  let x : K := ⟨v, (Submodule.mem_iInf _).mpr fun g => LinearMap.mem_ker.mpr (hv g)⟩
  have hx : r v = x := DFunLike.congr_fun hr x
  change op (dec.wightman s) f (K.subtype x) = 0
  simpa only [LinearMap.comp_apply, hx, LinearMap.zero_apply, map_zero] using hs v f

variable {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}

/-- The derivative in one coordinate acts continuously on Schwartz tests. -/
def partialTest (μ : Fin 4) : Test →L[ℂ] Test :=
  LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single μ 1 : Space)

/-- A prescribed gradient agrees with the four coordinate derivatives on tests. -/
theorem gradient {f : Test} {df : Fin 4 → Test} (hg : IsGradient f df) (μ : Fin 4) :
    df μ = partialTest μ f :=
  SchwartzMap.ext (hg μ)

/-- The real-time derivative identity holds simultaneously for all directions and labels. -/
theorem derivatives (dec : Decomposes o T hT P F) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (he : Euclidean o G) (hc : Continues T G) (laws : LabelLaws G j d δ δstar z y w) :
    ∀ᵐ s ∂P, ∀ μ v f, op (dec.wightman s) f (d μ v) =
      (if μ = 3 then I else -1 : ℂ) • op (dec.wightman s) (partialTest μ f) v := by
  refine ae_all_iff.mpr fun μ => ?_
  let c : ℂ := if μ = 3 then I else -1
  have h : ∀ v f, op hT f (d μ v) = op hT (partialTest μ f) ((c • LinearMap.id : V →ₗ[ℂ] V) v) := by
    intro v f
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    exact derivative V o G T he hT hc μ v _ (laws.derivative μ v) f _ (fun _ => rfl)
  filter_upwards [transfer dec hb _ _ _ h] with s hs
  intro v f
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, map_smul] using hs v f

/-- Each derivative term in the Euclidean conservation law contributes minus the test derivative. -/
theorem divergence (h : Wightman o T) (f : Test) (df : Fin 4 → Test)
    (hd : ∀ μ v, op h f (d μ v) = (if μ = 3 then I else -1 : ℂ) • op h (df μ) v)
    (a : Fin 4 → V) :
    op h f (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (a μ)) =
      -(∑ μ, op h (df μ) (a μ)) := by
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, hd, smul_smul]
  split_ifs <;> simp [I_mul_I]

/-- Each translation term acquires the same factor of I after continuation. -/
theorem translation (h : Wightman o T) (f : Test) (df : Fin 4 → Test)
    (hd : ∀ μ v, op h f (d μ v) = (if μ = 3 then I else -1 : ℂ) • op h (df μ) v)
    (v : V) (a : Fin 4 → ℂ) :
    op h f (∑ μ, (a μ * if μ = 3 then 1 else -I) • d μ v) =
      I • ∑ μ, a μ • op h (df μ) v := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, hd, smul_smul, smul_smul]
  split_ifs <;> simp [mul_comm]

/-- The null labels and the derivative rule imply all six field laws in one sector. -/
theorem assemble (h : Wightman o T) {o' : Ops (Field → ℂ)} (labels : TargetLabels o o' j)
    (laws : LabelLaws G j d δ δstar z y w)
    (hn : ∀ v, IsNull G v → ∀ f, op h f v = 0)
    (hd : ∀ μ v f, op h f (d μ v) = (if μ = 3 then I else -1 : ℂ) • op h (partialTest μ f) v) :
    FieldLaws T j δ δstar z y w := by
  have grad (f : Test) (df : Fin 4 → Test) (hg : IsGradient f df) (μ : Fin 4) (v : V) :
      op h f (d μ v) = (if μ = 3 then I else -1 : ℂ) • op h (df μ) v := by
    rw [gradient hg μ, hd]
  constructor
  · intro ρ σ α f
    rw [labels.antisymmetric ρ σ α]
    exact map_neg (op h f) _
  · intro α f df hg
    have he := hn _ (laws.conserved α) f
    rw [divergence h f df (grad f df hg) (fun μ => j (current z y μ α)), neg_eq_zero] at he
    exact he
  · intro α f
    have he := hn _ (laws.upper α) f
    rw [map_sub, map_smul, sub_eq_zero] at he
    exact he
  · intro α f
    exact hn _ (laws.lower α) f
  · intro α β v f df hg
    have he := hn _ (laws.algebra α β v) f
    rw [map_sub, map_add, map_smul, translation h f df (grad f df hg) v (fun μ => sigma μ α β),
      smul_smul, sub_eq_zero] at he
    exact he
  · intro α β v f
    have he := hn _ (laws.algebra_zero α β v) f
    rw [map_add] at he
    exact he

end Laws

/-- The equations of the Euclidean labels hold as field identities in almost every sector. -/
theorem lawsNode : LawsNode := by
  intro V _ _ o o' G j d δ δstar z y w T hT hb he hc hn labels laws S _ P F dec
  obtain ⟨b, hb⟩ := hb
  filter_upwards [Laws.kernel dec hb, Laws.derivatives dec hb he hc laws] with s hk hd
  exact Laws.assemble (dec.wightman s) labels laws (fun v hv => hk v (hn v hv)) hd

end
end TargetReconstruction

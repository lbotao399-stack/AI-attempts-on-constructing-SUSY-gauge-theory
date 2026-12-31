import TargetReconstruction.ChargeExtension.ComposeLimits

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Extension
open Filter Paper
open scoped Topology InnerProductSpace
noncomputable section

namespace Compose
open Algebra

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : Module.End ℂ T.domain} {δ δstar : Fin 2 → V →ₗ[ℂ] V}
  {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
  {q qstar : Fin 2 → Module.End ℂ T.domain}
  {A Astar : Fin 2 → Module.End ℂ (Core T)}

/-- The extended operators send approximating words to the prescribed Hilbert limits. -/
theorem charge_limit {x : ℕ → Core T} {ψ : T.domain}
    (hx : Converges E (fun n => (x n).val) ψ)
    {B : Module.End ℂ (Core T)} {b : Module.End ℂ T.domain}
    (hb : ∀ u : Core T, b u.val = (B u).val) (h : Controlled E b) :
    Tendsto (fun n => ev T (B (x n))) atTop (𝓝 (b ψ : T.H)) := by
  apply (hx.map h).hilbert.congr
  intro n
  exact congrArg T.domain.subtype (hb (x n))

/-- The energy bounds on the fields and the charge extend the variation identity. -/
theorem variation (hf : ∀ v f, Controlled E (T.field v f))
    (hd : ∀ ψ, ∃ x : ℕ → Core T, Converges E (fun n => (x n).val) ψ)
    {B : Module.End ℂ (Core T)} {b : Module.End ℂ T.domain}
    (hb : ∀ u : Core T, b u.val = (B u).val) (h : Controlled E b)
    {v w d : V} {f : Test}
    (hvar : ∀ x, B (phi T v f x) - phi T w f (B x) = phi T d f x)
    (ψ : T.domain) : b (T.field v f ψ) - T.field w f (b ψ) = T.field d f ψ := by
  obtain ⟨x, hx⟩ := hd ψ
  apply Subtype.ext
  rw [Submodule.coe_sub]
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hx.map (hf v f)).map h).hilbert.sub ((hx.map h).map (hf w f)).hilbert)
    (hx.map (hf d f)).hilbert (.of_forall fun n => ?_)
  change (b (phi T v f (x n)).val : T.H) - (T.field w f (b (x n).val) : T.H) = _
  rw [hb, hb]
  exact congrArg (ev T) (hvar (x n))

/-- Testing against words moves each charge off the transformed sequence by adjointness. -/
theorem covariance (W : Wightman o T) (D : WordCharges o T δ δstar Q Qstar)
    (hd : ∀ ψ, ∃ x : ℕ → Core T, Converges E (fun n => (x n).val) ψ)
    (hq : ∀ α, Controlled E (q α))
    (ha : ∀ α (x : Core T), (q α x.val : T.H) = Q α x.val)
    (hadj : ∀ α (ψ χ : T.domain), ⟪(qstar α ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), q α χ⟫_ℂ)
    (a : Space) (M : SL2) (α : Fin 2) (ψ χ : T.domain) (hχ : T.poincare a M ψ = χ) :
    T.poincare a M (q α ψ) = ∑ β, (M⁻¹).val α β • (q β χ : T.H) := by
  obtain ⟨x, hx⟩ := hd ψ
  let U := T.poincare a M
  apply (show Dense (Set.range (ev T)) from Algebra.dense W).eq_of_inner_right ℂ
  rintro _ ⟨z, rfl⟩
  change ⟪(z.val : T.H), U (q α ψ)⟫_ℂ = ⟪(z.val : T.H), _⟫_ℂ
  simp only [inner_sum, inner_smul_right, ← hadj, ← hχ]
  have ht := (U.continuous.tendsto _).comp hx.hilbert
  have hl := (U.continuous.tendsto _).comp (hx.map (hq α)).hilbert
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner hl)
    (tendsto_finsetSum Finset.univ fun β _ =>
      ((tendsto_const_nhds (x := (qstar β z.val : T.H))).inner ht).const_mul ((M⁻¹).val α β))
    (.of_forall fun n => ?_)
  obtain ⟨y, hy⟩ := moved W a M (x n)
  change T.poincare a M (x n).val = y.val at hy
  simp only [Function.comp_apply, U, ha, D.covariant a M α _ (x n).property y.val hy,
    hy, inner_sum, inner_smul_right, hadj]

/-- All six laws pass to the two families of extensions. -/
theorem laws (W : Wightman o T) (R : Regular T) (he : IsEnergy T E)
    (D : WordCharges o T δ δstar Q Qstar) (C : CoreLaws o T δ δstar Q Qstar A Astar)
    (hf : ∀ v f, Controlled E (T.field v f))
    (hd : ∀ ψ, ∃ x : ℕ → Core T, Converges E (fun n => (x n).val) ψ)
    (ha : ∀ α (x : Core T), q α x.val = (A α x).val)
    (hs : ∀ α (x : Core T), qstar α x.val = (Astar α x).val)
    (hq : ∀ α, Controlled E (q α)) (ht : ∀ α, Controlled E (qstar α)) :
    ChargeLaws o T δ δstar q qstar := by
  have adj (α) (ψ χ : T.domain) : ⟪(qstar α ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), q α χ⟫_ℂ := by
    obtain ⟨x, hx⟩ := hd ψ
    obtain ⟨y, hy⟩ := hd χ
    exact tendsto_nhds_unique_of_eventuallyEq
      ((charge_limit hx (hs α) (ht α)).inner hy.hilbert)
      (hx.hilbert.inner (charge_limit hy (ha α) (hq α)))
      (.of_forall fun n => C.adjoint α (x n) (y n))
  refine ⟨adj, ?_, ?_, covariance W D hd hq ?_ adj,
    fun α v f => variation hf hd (ha α) (hq α) (C.variation α v f),
    fun α v f => variation hf hd (hs α) (ht α) (C.variation_star α v f)⟩
  · intro α β ψ χ
    obtain ⟨x, hx⟩ := hd ψ
    obtain ⟨y, hy⟩ := hd χ
    exact tendsto_nhds_unique_of_eventuallyEq
      (((charge_limit hx (hs α) (ht α)).inner (charge_limit hy (hs β) (ht β))).add
        ((charge_limit hx (ha β) (hq β)).inner (charge_limit hy (ha α) (hq α))))
      ((tendsto_finsetSum Finset.univ fun μ _ =>
        (hx.hilbert.inner (hy.momentum W R he μ)).const_mul (sigma μ α β)).const_mul 2)
      (.of_forall fun n => C.algebra α β (x n) (y n))
  · intro α β ψ χ
    obtain ⟨x, hx⟩ := hd ψ
    obtain ⟨y, hy⟩ := hd χ
    exact tendsto_nhds_unique_of_eventuallyEq
      (((charge_limit hx (hs α) (ht α)).inner (charge_limit hy (ha β) (hq β))).add
        ((charge_limit hx (hs β) (ht β)).inner (charge_limit hy (ha α) (hq α))))
      tendsto_const_nhds (.of_forall fun n => C.algebra_zero α β (x n) (y n))
  · intro α x
    rw [ha]
    exact (C.agree α x).1

end Compose

/-- The word laws, energy estimates and extension theorem imply the full domain statement. -/
theorem composeNode : ComposeNode := by
  intro core bound extend V _ _ o T δ δstar Q Qstar W R U D mixed pure
  obtain ⟨E, he, hf, hd⟩ := Compose.scale W R
  obtain ⟨A, Astar, C⟩ := core V o T δ δstar Q Qstar W R U D mixed pure
  have hb := bound V o T δ δstar Q Qstar A Astar E W R D C he
  have ext := extend V o T E W R he
  choose q ha hq using fun α => ext (A α) (fun k x => (hb α k x).1)
  choose qstar hs ht using fun α => ext (Astar α) (fun k x => (hb α k x).2)
  refine ⟨q, qstar, Compose.laws W R he D C hf hd ha hs
    (fun α k => ⟨k+1, 2, hq α k⟩) (fun α k => ⟨k+1, 2, ht α k⟩), ?_, ?_⟩
  · intro α ψ hψ
    let x : Algebra.Core T := ⟨ψ, hψ⟩
    change (q α x.val : T.H) = _ ∧ (qstar α x.val : T.H) = _
    rw [ha, hs]
    exact C.agree α x
  · intro α Ω hΩ
    have hv : Ω = (Algebra.vac W).val := Subtype.ext hΩ
    obtain ⟨h, hstar⟩ := C.vacuum α (Algebra.vac W) rfl
    rw [hv, ha, hs, h, hstar]
    exact ⟨rfl, rfl⟩

end
end TargetReconstruction.Extension

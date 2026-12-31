import ChargeLimit.UnitaryFields

/-! Equality of ordered data and equality of current coefficients force
agreement of both charges on the polynomial core, even if the supplied
supersymmetry records use larger domains. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Ordered.Equivalent
open Physical GNS GNS.Realization
variable {T R : QuantumTheory} {V : SectorBase T} {W : SectorBase R}
    {U : T.H ≃ₗᵢ[ℂ] R.H}

theorem charge (h : Equivalent V W U)
    (a : Supersymmetry T) (b : Supersymmetry R) (hz : a.z = b.z) (hy : a.y = b.y)
    (i : Fin 2) (u : T.domain) (v : R.domain)
    (hu : u ∈ polynomials (kinBase V)) (he : U u = v) :
    U (a.Q i u) = b.Q i v := by
  apply (total W).eq_of_inner_right ℂ
  intro q
  let s := domainEval (kinBase V) q
  let t := domainEval (kinBase W) q
  have hm : U s = t := h.domain q
  rw [← domainEval_val (kinBase W) q]
  change ⟪(t:R.H),U (a.Q i u)⟫_ℂ = ⟪(t:R.H),b.Q i v⟫_ℂ
  rw [← hm,U.inner_map_map]
  have h₁ := a.charge i standard standard.property s u
  have h₂ := b.charge i standard standard.property t v
  rw [hm]
  refine tendsto_nhds_unique (h₁.congr (fun n => ?_)) h₂
  rw [← hm,← hz,← hy,← h.current _ _ _ _ _ u v hu he,U.inner_map_map]

theorem charge_star (h : Equivalent V W U)
    (a : Supersymmetry T) (b : Supersymmetry R) (hz : a.z = b.z) (hy : a.y = b.y)
    (i : Fin 2) (u : T.domain) (v : R.domain) (he : U u = v) :
    U (a.Qstar i u) = b.Qstar i v := by
  apply (total W).eq_of_inner_right ℂ
  intro q
  let s := domainEval (kinBase V) q
  let t := domainEval (kinBase W) q
  have hm : U s = t := h.domain q
  rw [← domainEval_val (kinBase W) q]
  change ⟪(t:R.H),U (a.Qstar i u)⟫_ℂ = ⟪(t:R.H),b.Qstar i v⟫_ℂ
  rw [← inner_conj_symm,← inner_conj_symm (t:R.H) (b.Qstar i v),b.adjoint,
    ← h.charge a b hz hy i s t (represents V q) hm,← he,← hm,U.inner_map_map,U.inner_map_map,
    a.adjoint]

end ChargeLimit.Ordered.Equivalent

import CommonRing.OrderedNull
import CommonRing.SeparatedVariation

/-! Only a spanning list of actual null representatives is needed. The same compensated vacuum divides every entry. -/
noncomputable section
open Filter Topology Set
open XuGap.NativeFunctionalAQuotient947
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2000000

variable {P N : Type*} {l : Filter P} {k : P → Filter N}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

structure PeriodicRows (l : Filter P) (k : P → Filter N) (Z : P → N → ℝ)
    (F : E →ₗ[ℂ] ℂ) (null : Submodule ℂ E) where
  raw : P → N → E →ₗ[ℂ] ℂ
  mean : P → N → E →ₗ[ℂ] ℂ
  spectator : P → N → ℂ
  R : P → E →ₗ[ℂ] ℂ
  fixed : ∀ y, ∀ᶠ p in l, Tendsto (fun n =>
    centeredRead (Z p n) (raw p n) (mean p n) (spectator p n) y) (k p) (𝓝 (R p y))
  limit : ∀ y, Tendsto (fun p => R p y) l (𝓝 (F y))
  I : Type
  L : I → P → N → E →ₗ[ℂ] ℂ
  B : I → P → E →ₗ[ℂ] ℂ
  A : I → E →ₗ[ℂ] ℂ
  inner : ∀ i y, ∀ᶠ p in l, Tendsto (fun n => L i p n y) (k p) (𝓝 (B i p y))
  outer : ∀ i y, Tendsto (fun p => B i p y) l (𝓝 (A i y))
  detect : ∀ y, (∀ i, A i y = 0) → y = 0
  d : ℕ
  v : Fin d → E
  cover : null ≤ Submodule.span ℂ (range v)
  x : Fin d → P → N → E
  b : Fin d → I → P → ℂ
  matchAt : ∀ j i, ∀ᶠ p in l, Tendsto (fun n =>
    L i p n (x j p n - v j)) (k p) (𝓝 (b j i p))
  vanish : ∀ j i, Tendsto (b j i) l (𝓝 0)
  cancel : ∀ j, ∀ᶠ p in l, Tendsto (fun n =>
    raw p n (x j p n) - spectator p n * mean p n (x j p n)) (k p) (𝓝 0)

variable [NeBot l] (hk : ∀ p, NeBot (k p)) {Z : P → N → ℝ} {F : E →ₗ[ℂ] ℂ}
    (c : P → ℝ) (floor : ∀ᶠ p in l, 0 < c p ∧ ∀ᶠ n in k p, c p ≤ Z p n)
    {null : Submodule ℂ E} (r : PeriodicRows l k Z F null)

include hk floor r in
theorem PeriodicRows.descend :
    ∃ m : (E ⧸ null) →ₗ[ℂ] ℂ, ∀ x, m (null.mkQ x) = F x := by
  have h : null ≤ LinearMap.ker F := by
    apply r.cover.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (ordered_null hk r.L r.B r.A r.inner r.outer r.detect
      (r.x j) (r.v j) (r.b j) (r.matchAt j) (r.vanish j) Z r.raw r.mean r.spectator c floor
      r.R F r.fixed r.limit (r.cancel j))
  exact ⟨null.liftQ F h, fun _ => rfl⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ ξP : ℂ}

include hk floor in
theorem periodic_from_null (V : SeparatedVariation S ξ)
    (rows : PeriodicRows l k Z F (LinearMap.range S.variation)) (U : S.G → ℝ → E)
    (moved : ∀ g, Tendsto (fun t => F (U g t) - F (S.act g (V.D t))) atTop (𝓝 0))
    (periodic : ∀ g, Tendsto (fun t => ξP - ξ - F (U g t)) atTop (𝓝 0)) :
    ξP = ξ := by
  obtain ⟨m,hm⟩ := PeriodicRows.descend hk c floor rows
  refine V.periodic F (fun y => ?_) U moved periodic
  rw [← hm,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr
    (show S.variation y ∈ LinearMap.range S.variation from ⟨y,rfl⟩),map_zero]

#print axioms XuGap.NativeSchwartz.PeriodicRows
#print axioms XuGap.NativeSchwartz.PeriodicRows.descend
#print axioms XuGap.NativeSchwartz.periodic_from_null
end XuGap.NativeSchwartz

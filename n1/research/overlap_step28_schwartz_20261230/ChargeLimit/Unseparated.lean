import ChargeLimit.VacuumDomain
import ChargeLimit.ShearRegular
import ChargeLimit.LawCriterion
import ChargeLimit.MeanWick

/-! Operator form of the sector hypotheses. Retain all clauses of
the article's Wightman record except uniqueness of the vacuum.
The input Hilbert space is allowed to have arbitrary vacuum rank. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace ChargeLimit.Physical
open Ordered GNS Vacua
variable {T : QuantumTheory}

structure Unseparated (T : QuantumTheory) : Prop extends SectorBase T where
  vacuum_unit : ‖T.vacuum‖ = 1
  spectrum : SpectrumCondition T
  antisymmetric : Vacua.Antisymmetric T
  analytic : ∀ {k} (l : Fin k → Paper.Field), DifferentiableOn ℂ (T.continued l) (tube k)
  boundary : ∀ {k} (l : Fin k → Paper.Field) (h : Fin k → Test),
    (∀ ε > 0, Integrable fun x : Fin k → X =>
      (∏ j, h j (x j)) * T.continued l (shifted ε x)) ∧
    Tendsto (fun ε => ∫ x : Fin k → X, (∏ j, h j (x j)) * T.continued l (shifted ε x)) (𝓝[>] 0)
      (𝓝 ⟪T.vacuum,T.word (List.ofFn fun j => (l j,h j)) ⟨T.vacuum,vacuum_mem⟩⟫_ℂ)

def SmoothDomain (T : QuantumTheory) : Prop :=
  ∀ x, ContDiff ℝ ∞ (fun a => T.poincare a 1 x) → x ∈ T.domain

theorem fixed_domain (W : SectorBase T) (h : SmoothDomain T) : Vacua.Fixed W ≤ T.domain := by
  intro x hx
  have he : (fun a => T.poincare a 1 x) = fun _ => x := funext fun a => hx a
  exact h x (he.symm ▸ contDiff_const)

namespace Unseparated
variable (H : Unseparated T)

abbrev W : SectorBase T := H.toSectorBase
abbrev V : Kinematics T := kinBase H.W
abbrev number := vacuumNumber H.V

theorem spectral : SpectralMoments H.number := by
  refine ⟨?_,Realization.invariant H.V,Realization.energy H.W H.spectrum⟩
  refine ⟨?_,Realization.positive _,?_,?_,?_,?_⟩
  · change ⟪T.vacuum,T.vacuum⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,H.vacuum_unit]
    simp
  · intro l z f g u v
    simp only [number,← Realization.inner_eq]
    change ⟪(vec H.V u:T.H),(T.field l (z • f + g) (vec H.V v):T.H)⟫_ℂ =
      z * ⟪(vec H.V u:T.H),(T.field l f (vec H.V v):T.H)⟫_ℂ +
        ⟪(vec H.V u:T.H),(T.field l g (vec H.V v):T.H)⟫_ℂ
    rw [H.linear,Submodule.coe_add,Submodule.coe_smul,inner_add_right,inner_smul_right]
  · intro l u v
    simp only [number,← Realization.inner_eq]
    exact H.tempered l (vec H.V u) (vec H.V v)
  · intro l r f g hs u v
    rw [← Realization.inner_eq,← Realization.inner_eq]
    change ⟪(vec H.V u:T.H),(T.field l f (T.field r g (vec H.V v)):T.H)⟫_ℂ =
      _ * ⟪(vec H.V u:T.H),(T.field r g (T.field l f (vec H.V v)):T.H)⟫_ℂ
    rw [H.local_ l r f g hs,Submodule.coe_smul,inner_smul_right]
  intro ρ σ α f u v
  rw [← Realization.inner_eq,← Realization.inner_eq]
  change ⟪(vec H.V u:T.H),(T.field (.strength ρ σ α) f (vec H.V v):T.H)⟫_ℂ =
    -⟪(vec H.V u:T.H),(T.field (.strength σ ρ α) f (vec H.V v):T.H)⟫_ℂ
  rw [H.antisymmetric,Submodule.coe_neg,inner_neg_right]

theorem table : Ordered.Regular (sector T) ∧ (sector T).moment = H.number := by
  apply Tubes.projection_regular (fun _ l => T.continued l) (fun _ l => H.analytic l)
  intro k l
  refine ⟨fun f => (H.boundary l f).1,fun f => ?_⟩
  rw [number,vacuumNumber,vec,product_word]
  exact (H.boundary l f).2

theorem agrees (n) : Agrees (sector T) (Tubes.euclidean H.number) n :=
  (agrees_iff H.table.1 H.spectral.table.1).mpr
    (H.table.2.trans H.spectral.table.2.symm) n

theorem tube_eq {k : ℕ} (l : Fin k → Paper.Field) {z : ComplexPoints k}
    (hz : z ∈ tube k) :
    T.continued l z = Tubes.continuation
      (Tubes.frequency (Tubes.distribution H.number l)) z := by
  have hp : Provides (sector T) l (T.continued l) := ⟨H.analytic l,fun _ _ => rfl⟩
  have hq : Provides (sector T) l (Tubes.continuation
      (Tubes.frequency (Tubes.distribution H.number l))) :=
    ⟨(H.spectral.restricted l).holomorphic,fun f hf => H.agrees k l f hf⟩
  exact hp.unique hq hz

theorem tests (hd : Vacua.Fixed H.W ≤ T.domain) (hr : RegularShear H.W) : LawTests H.number :=
  ⟨H.spectral,bounds_of_domain H.W hd,(scalars_iff H.W).mp ((regular_iff H.W).mp hr)⟩

theorem bounded (hd : SmoothDomain T) (hr : RegularShear H.W) : BoundedLaw H.number :=
  bounded_law_iff.mpr (H.tests (fixed_domain H.W hd) hr)

end Unseparated
end ChargeLimit.Physical

import Paper.PlaquettePrice
import Paper.Reweight

/-! # The initial sharp density as a reweighted smooth-cutoff integral -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Phase YM.CF.Paige
open YM.CF.Spire YM.CF.Brace YM.CF.Drapes YM.CF.Peaks YM.CF.Scroll YM.CF.Vault
open MeasureTheory Filter
open scoped Topology
open YM.WilsonStartup YM.Wilson YM.CF.Reef YM.RG
open YM.Lattice (Face Per faceValue PlaqAxes)
open YM.CF.Skye
variable {L m B : ℕ+} {j : ℕ} {o : Odd L.val} {Y : Pricing j L o (Thread j)}
    {e : ℝ} {P : Grasp Y B e} (K : Pearl P) (k : P.roundZ ≤ (CSide m B).val)
    {M : Male} (a : M.val = 1)
    {t u d : ℝ} {r : ℕ} {T : Orbit (CSide m B) → Pane (CSide m B)}
    (l : Roof (CSide m B) u d r T) (h : t ≤ u) (p : d ≤ e) (v : 0 < t)
    (b : Clip) (β : ℝ)
include K k a l h p v
/-- The exact normalized reweighting of each ordered word, with
the original plaquette action and cutoff kept on the right-hand side. -/
theorem transfer_word {c : SU2 → ℝ} (hc : IsCutoff c) (β₀ : ℝ)
    (s : ∀ U ∈ hardSet (CSide m B * 2) t, 0 < wilsonWeight β₀ c U)
    {O : GaugeField (CSide m B * 2) → Grassmann (CSide m B)} (w : Tame O) :
    let F := fun V : Skin m B => β * ∑ i : Face (Per (CSide m B * 2)), flowPrice b (faceValue V i)
    let R := relative β₀ c t (fun U => F (fieldEquiv _ U))
    let μ := (prior group (CSide m B * 2)).prod (depot (CSide m B))
    let n := fun V : Orbit (CSide m B) => inner ℂ (mateK _)
      (acts (sourceOperator (O ((fieldEquiv _).symm V.1))) (initial P M t F V.1))
    let Z := ∫ V : Orbit (CSide m B), inner ℂ (mateK _) (initial P M t F V.1) ∂μ
    let D := expectation β₀ c (fun U => (R U : ℂ) • (1 : Grassmann (CSide m B)))
    Tame (fun U => (R U : ℂ) • O U) ∧ Integrable n μ ∧ 0 < Z ∧ 0 < D ∧
    (∫ V, n V ∂μ) / Z = expectation β₀ c (fun U => (R U : ℂ) • O U) / D := by
  intro F R μ n Z D
  have z : Continuous F := sum_continuous b β
  have f : Continuous (fun U => F (fieldEquiv _ U)) := hard_continuous F z
  obtain ⟨g,t',q⟩ := roof_word K k a l h p v F z w
  exact ⟨relative_tame hc β₀ _ f s w,g,t',relative_positive hc β₀ v _ f s,
    q.symm.trans (relative_quotient hc β₀ _ s O).symm⟩

end
end Paper.Occupied

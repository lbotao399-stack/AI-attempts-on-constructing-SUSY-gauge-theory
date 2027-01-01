import ChargeLimit.Plaquettes.Supply
import ChargeLimit.Plaquettes.Variational

/-! An actual sequence of the article's finite normalized functionals. Its common subsequence is selected after fixing the bare scalar mixing. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Contact (weight distributionAt Protected)
open Bulk (count)
open scoped SchwartzMap
variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {a β : ι → ℝ} {z : ι → ℂ}
  {R : ℝ} {c : SU2 → ℝ} {i j : Fin 4} {L : Ordered.Regulators}

open Ordered

theorem physical {a β : ℕ → ℝ} (ha : ∀ r, 0 < a r) (h₀ : Tendsto a atTop (𝓝 0))
    (hb : Tendsto β atTop atTop) :
    ∃ (L : Regulators) (φ : ℕ → ℕ) (u : Plane → ℝ), L.a = a ∧ L.β = β ∧
      L.Z = (fun r => critical a β r • (1 : Finite.MatrixZ)) ∧ L.Scaling ∧
      Finite.Protected L ∧ (∀ r, L.denominator r ≠ 0) ∧ StrictMono φ ∧
      ∀ q : Plane, 0 < u q ∧ (u q : ℂ) • Contact.delta ≠ 0 ∧
        Tendsto (L.functional (Contact.doublet q.val.1 q.val.2) ∘ φ)
          atTop (𝓝 ((u q : ℂ) • Contact.delta)) ∧
        ∀ f : 𝓢(Points 2,ℂ), TimeOrdered f →
          ∀ r, L.correlation (Contact.doublet q.val.1 q.val.2) f r = 0 := by
  obtain ⟨c,n,p,hw,_⟩ := supply ha h₀ hb
  obtain ⟨φ,u,hφ,_,hu⟩ := simultaneous p
  let L : Regulators := ⟨c,n,a,β,fun r => critical a β r • (1 : Finite.MatrixZ)⟩
  have hs : L.Scaling :=
    ⟨p.cutoff,ha,h₀,p.period,hb,fun r => Contact.scalar_grade _⟩
  refine ⟨L,φ,u,rfl,rfl,rfl,hs,hw,Finite.always_normalized hs,hφ,fun q =>
    ⟨(hu q).1,(hu q).2.1,(hu q).2.2,?_⟩⟩
  intro f hf r
  exact (Contact.ordered (n r) (a r) (β r) (c:=c)
    (critical a β r • (1:Finite.MatrixZ)) (Contact.doublet q.val.1 q.val.2) hf).symm.trans
      (Contact.selection (hw r) (a r) (β r) (fun _ => Contact.scalar_row (critical a β r) _)
        (Contact.doublet_charge q.val.1 q.val.2) f)

end ChargeLimit.Plaquettes

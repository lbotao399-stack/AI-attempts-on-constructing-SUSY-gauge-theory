import TargetReconstruction.Current.TwiceFlux

/-!
# The flux of the variation of a current is the double variation
-/

namespace TargetReconstruction.Current
open Complex MeasureTheory Filter Paper Function Cone Cone.Words
open scoped Topology
noncomputable section
namespace Twice
open Flux (hit)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {D D' : Module.End ℂ V} {J : Fin 4 → V}
open Cone.Variation

/-- Applying parity before taking the flux limit shows that the variation is odd. -/
theorem fluxOdd (E : RightAngles o G) (h : ∀ μ, IsNull G (o.par (J μ) + J μ))
    (F : IsFlux o G J D) (v : V) : IsNull G (o.par (D v) + D (o.par v)) := by
  intro k i u x hx
  rw [MultilinearMap.map_update_add, ← parG E hx (update u i (o.par (D v))),
    parUpdate, twice, add_eq_zero_iff_eq_neg]
  let w := update (pre o i u) i (o.par v)
  have e : o.par ∘ w = update (pre o i (o.par ∘ u)) i v := by
    unfold w
    rw [parUpdate, twice]
    congr 1
    funext n
    by_cases hn : n < i <;> simp [pre, hn]
  rw [← hitPre o D, ← hitPre o D i u, ← e]
  exact tendsto_nhds_unique (F k (o.par ∘ w) x hx i)
    ((F k w x hx i).neg.congr' ((boxParity E h hx w (x i)).mono fun _ eq => eq.symm))

end Twice

/-- The two Ward identities turn the varied current flux into the sum of both orders. -/
theorem twiceNode : TwiceNode := by
  intro V _ _ o G d J D D' E h F L W k i u x hx
  rw [← Twice.sumHits W (Twice.fluxOdd E h F) L.odd hx u i]
  exact (tendsto_finsetSum Finset.univ fun n _ => F k (Flux.hit o D' n u) x hx i).congr'
    ((Twice.boxWard E h W hx u (x i)).mono fun _ e => e.symm)

end
end TargetReconstruction.Current

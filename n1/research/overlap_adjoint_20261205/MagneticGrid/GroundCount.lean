import PlaneSpin
import OrbitFibers

/-!
# Only the favored spin component can use either magnetic ground orbit
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M : ℕ} [NeZero L] [NeZero M]
  (p : Orbit ι L) (q : Orbit κ M)

def curvaturePrice (u : Line (ι × κ)) : ℝ :=
  (∑ j, (‖secondX p (col u j)‖^2 + ‖secondY p (col u j)‖^2)) +
  (∑ i, (‖secondX q (row u i)‖^2 + ‖secondY q (row u i)‖^2))

omit [NeZero L] [NeZero M] in
theorem spin_cost (b c : Bool) (u : Line (ι × κ)) :
    costBoth p q b c u = 2*spinPrice p q b c u + 5000*curvaturePrice p q u := by
  rw [spinPrice,norm_cols (firstPlane p b u),norm_rows (secondPlane q c u)]
  have x (j : κ) : col (firstPlane p b u) j = xForm p b (col u j) := rfl
  have y (i : ι) : row (secondPlane q c u) i = xForm q c (row u i) := rfl
  simp only [x,y,costBoth,curvaturePrice,xCost,sum_add_distrib,←Finset.mul_sum]
  ring

abbrev ChargedRead (p : Orbit ι L) (q : Orbit κ M) :=
  (chainSpace p →ₗ[ℂ] ℂ) →ₗ[ℂ] chainSpace q

def readOrbit : Section (ι × κ) →ₗ[ℂ] ChargedRead p q :=
  (twoPlanes (chainSpace p) (chainSpace q)).comp (entry 0)

theorem charged_rank (hp : speed L ≤ 1/16) (hq : speed M ≤ 1/16)
    {r t : ℕ} (h : Fintype.card ι = L*r) (e : Fintype.card κ = M*t) :
    finrank ℂ (ChargedRead p q) ≤ r*t := by
  exact (planes_rank (chainSpace p) (chainSpace q)).trans_le
    (Nat.mul_le_mul (orbit_rank p hp h) (orbit_rank q hq e))

theorem charged_bound (hp : speed L ≤ 1/16) (hq : speed M ≤ 1/16)
    (ep : Even L) (eq : Even M) {s : ℝ} (hs : 0 ≤ s)
    (sp : s ≤ speed L) (sq : s ≤ speed M)
    (u : Section (ι × κ)) (test : readOrbit p q u = 0) :
    s*‖u‖^2 ≤ 2*‖orbitSlash p q u‖^2 +
      5000*∑ i, curvaturePrice p q (entry i u) := by
  have k (i : Fin 4) (b c : Bool) (h : b=false → c=false → i=0) :
      s * ‖entry i u‖^2 ≤ 2 * spinPrice p q b c (entry i u) +
      5000*curvaturePrice p q (entry i u) := by
    rw [←spin_cost]
    apply planes_bound p q hp hq ep eq hs sp sq
    intro hb hc
    rw [h hb hc]
    exact test
  rw [norm_split,Fin.sum_univ_four,orbit_square,Fin.sum_univ_four]
  linarith only [k 0 false false (by decide),k 1 false true (by decide),
    k 2 true false (by decide),k 3 true true (by decide)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_cost
#print axioms XuGap.MagneticGrid.charged_rank
#print axioms XuGap.MagneticGrid.charged_bound

import ActualFineMarkGeometry
import Paper.Wilson

/-! The continuous original fine Wilson weight has open nonzero locus.
At a supported base field a continuous one-link turn is locally on
that SAME support. Apply the owner actual weight regularity theorem,
not an unproved claim that every weak gap inequality is strict. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Filter
open scoped Topology
variable {N:ℕ+}

def turnFine (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (g:SU2) :
    GaugeField (N*2) := Function.update U (fineFirst e) (g*U (fineFirst e))

theorem turnFine_one (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) :
    turnFine U e 1=U := by
  unfold turnFine
  rw [one_mul,Function.update_eq_self]

theorem turnFine_continuous (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) {g:ℝ→SU2}
    (hg:Continuous g) : Continuous fun t=>turnFine U e (g t) := by
  unfold turnFine
  exact continuous_const.update _ (hg.mul continuous_const)

theorem support_eventually_ne_zero (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) {g:ℝ→SU2}
    (hg:Continuous g) (hg0:g 0=1) (hW:wilsonWeight β c U≠0) :
    ∀ᶠ t in 𝓝 (0:ℝ),wilsonWeight β c (turnFine U e (g t))≠0 := by
  have hcont : Continuous fun t:ℝ=>wilsonWeight β c (turnFine U e (g t)) :=
    (wilsonFamily N β hc).continuous.comp (turnFine_continuous U e hg)
  apply hcont.continuousAt.eventually_ne
  simpa only [hg0,turnFine_one] using hW

theorem support_eventually_regular (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) {g:ℝ→SU2}
    (hg:Continuous g) (hg0:g 0=1) (hW:wilsonWeight β c U≠0) :
    ∀ᶠ t in 𝓝 (0:ℝ),Regular (fermionLinks (turnFine U e (g t))) := by
  exact (support_eventually_ne_zero β hc U e hg hg0 hW).mono
    (fun t ht=>(wilsonFamily N β hc).regular (turnFine U e (g t)) ht)

#print axioms support_eventually_ne_zero
#print axioms support_eventually_regular
end Step18Aux.LocalHeat.Mark

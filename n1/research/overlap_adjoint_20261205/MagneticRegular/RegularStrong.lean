import RegularCover
import RegularTotal
import RegularDivergence

/-!
# From the weak equation to the pointwise equation with no change of connection
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}

theorem cover_green (ε : ℝ) (a : ContDiff ℝ ∞ u)
    (b : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    (∫ x, ⟪u x,continuumDirac ε f x⟫_ℂ) +
      (∫ x, ⟪continuumDirac ε u x,f x⟫_ℂ) = 0 := by
  have r := regular_dirac ε a
  have m := regular_pairing (u:=u) a.continuous.locallyIntegrable
    (regular_dirac ε b).continuous (dirac_compact ε b k)
  have n := regular_pairing r.continuous.locallyIntegrable b.continuous k
  have c (i : Fin 4) := compact_derivative (e i) (regular_flux i a b) (compact_flux i u k)
  rw [←integral_add m n]
  simp_rw [←spin_divergence ε a b]
  rw [integral_finset_sum Finset.univ (fun i _ => (c i).1)]
  exact Finset.sum_eq_zero fun i _ => (c i).2

theorem strong_cover (a : ContDiff ℝ ∞ u) (t : weakCover ε u) :
    harmonic ε u := by
  let v := continuumDirac ε u
  have q : ContDiff ℝ ∞ v := regular_dirac ε a
  have c : Continuous (fun x => ⟪v x,v x⟫_ℂ) := q.continuous.inner q.continuous
  have d : (fun x => ⟪v x,v x⟫_ℂ) = 0 := by
    apply (Continuous.ae_eq_iff_eq volume c continuous_const).mp
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable
    intro h b k
    have r : HasCompactSupport (fun x => h x • v x) := k.smul_right (f':=v)
    have e := cover_green ε a (b.smul q) r
    rw [t _ (b.smul q) r,zero_add] at e
    simp only [←inner_smul_right_eq_smul]
    exact e
  intro x j
  have z : v x = 0 := inner_self_eq_zero.mp (congrFun d x)
  exact congrArg (fun w : Fiber => w j) z

theorem harmonic_representative (hu : LocallyIntegrable u) (t : weakCover ε u) :
    ∃ v : Vec → Fiber, ContDiff ℝ ∞ v ∧ v =ᵐ[volume] u ∧ harmonic ε v := by
  obtain ⟨v,a,b⟩ := cover_smooth hu t
  exact ⟨v,a,b,strong_cover a (cover_weak_congr t b)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_green
#print axioms XuGap.MagneticGrid.strong_cover
#print axioms XuGap.MagneticGrid.harmonic_representative

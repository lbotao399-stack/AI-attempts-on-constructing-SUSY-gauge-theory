import SelectedSector.EndpointEnergy

/-! Differentiate at the current bare coupling. The insertion is the full plaquette deficit, with the constant removed in the ratio. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeGap.Xi LatticeDag.BoundsSplit
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def plaquetteMeanA (tr : Trajectory) (i N : ℕ) :=
  let p := ordinaryLaw (tr.lattice i N) (tr.β i N) (tr.β_nonneg i N)
  p.moment 1 / p.moment 0

def plaquetteMeanP (tr : Trajectory) (i N : ℕ) :=
  let p := periodicLaw (tr.lattice i N) (tr.β i N)
  p.moment 1 / p.moment 0

theorem raw_ratio {β : ℝ} (g : Geometry) (hb : 0 ≤ β) :
    ratio g.n = fun b => (periodicLaw g β).realTilt (β-b) /
      (ordinaryLaw g β hb).realTilt (β-b) := by
  funext b
  unfold ratio
  have a := ordinary_tilt_real g hb (β-b)
  have p := periodic_tilt_real g β (β-b)
  rw [sub_sub_cancel] at a p
  rw [p,a,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem raw_derivative (tr : Trajectory) (i N : ℕ) :
    logDeriv (ratio (tr.size i N)) (tr.β i N) =
      plaquetteMeanA tr i N - plaquetteMeanP tr i N := by
  let g := tr.lattice i N
  let β := tr.β i N
  let A := ordinaryLaw g β (tr.β_nonneg i N)
  let P := periodicLaw g β
  have ha : 0 < A.realTilt (β-β) := by
    have v := ordinary_tilt_real g (tr.β_nonneg i N) 0
    simp only [sub_zero,neg_zero,zero_mul,Real.exp_zero,one_mul] at v
    rw [sub_self]
    exact (show 0 < (denominator (n:=g.n) β 0).re from
      actualU2_original_denominator_positive ⟨g,1,one_pos,β,tr.β_nonneg i N⟩).trans_eq v
  have hp : 0 < P.realTilt (β-β) := by
    have v := periodic_tilt_real g β 0
    simp only [sub_zero,neg_zero,zero_mul,Real.exp_zero,one_mul] at v
    rw [sub_self]
    exact (flux_massless_pos g β).trans_eq v
  let f := fun b => β-b
  have df : HasDerivAt f (-1) β := (hasDerivAt_id' β).const_sub β
  have da := (A.tilt_derivative (f β)).comp β df
  have dp := (P.tilt_derivative (f β)).comp β df
  rw [raw_ratio g (tr.β_nonneg i N)]
  change logDeriv (fun b => (P.realTilt ∘ f) b / (A.realTilt ∘ f) b) β =
    A.moment 1 / A.moment 0 - P.moment 1 / P.moment 0
  rw [logDeriv_div β hp.ne' ha.ne' dp.differentiableAt da.differentiableAt,
    logDeriv_apply,logDeriv_apply,dp.deriv,da.deriv]
  have k (p : PlaquetteLaw g.n) : p.reading 1 0 = p.moment 1 := by
    simp [PlaquetteLaw.reading,PlaquetteLaw.moment]
  simp only [Function.comp_apply,f,sub_self,k,PlaquetteLaw.tilt_zero]
  ring

#print axioms XuGap.SelectedSector.plaquetteMeanA
#print axioms XuGap.SelectedSector.plaquetteMeanP
#print axioms XuGap.SelectedSector.raw_ratio
#print axioms XuGap.SelectedSector.raw_derivative
end XuGap.SelectedSector

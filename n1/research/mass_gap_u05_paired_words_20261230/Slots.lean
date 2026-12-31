import LatticeDag.Ordered.Mean
import LatticeDag.Witness.Corr

/-! A finite list of derivative evaluations and the scalar functional at this cutoff. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable (D : Notes tr) (i N : ℕ) (V : Fin k → Label)

abbrev Samples := Option (Slots D.R i N V)

def parts (j : Fin k) : Samples D i N V → Config (tr.size i N) → Obs (tr.size i N)
  | none => fun _ => 1
  | some q => fun U => order ((tr.a N ^ 4 : ℂ) •
      polyAt (tr.a N) U q.1 (D.R.ren i N (V j) q.2))

theorem good_parts (j : Fin k) (q : Samples D i N V) :
    parts D i N V j q ∈ Good (tr.size i N) := by
  cases q with
  | none => exact good_const _
  | some q =>
    exact good_order ((Good _).smul_mem (tr.a N ^ 4 : ℂ)
      (good_poly _ q.1 (D.R.ren i N (V j) q.2)))

def points (j : Fin k) (f : Test) : Samples D i N V → ℂ
  | none => -D.z i N (V j) f
  | some q => LatticeDag.ChargeWitness.read D.R i N V f q

def pointMap (h : Conventions D) (j : Fin k) : Test →ₗ[ℂ] (Samples D i N V → ℂ) where
  toFun := points D i N V j
  map_add' f g := by
    funext q
    cases q <;> simp [points,LatticeDag.ChargeWitness.read,profile_add,(h.linear i N (V j)).map_add,add_comm]
  map_smul' c f := by
    funext q
    cases q <;> simp [points,LatticeDag.ChargeWitness.read,profile_smul,(h.linear i N (V j)).map_smul]

theorem point_cont (j : Fin k) (hz : Continuous (D.z i N (V j))) :
    Continuous (points D i N V j) := by
  refine continuous_pi ?_
  intro q
  cases q with
  | none => exact hz.neg
  | some q =>
    have e : ∀ γ : List (Fin 4), Continuous (profile γ) := by
      intro γ
      induction γ with
      | nil => exact continuous_id
      | cons μ γ ih => exact (SchwartzMap.pderivCLM ℂ _).continuous.comp ih
    exact ((BoundedContinuousFunction.continuous_eval_const (x := (massless tr).pos i N q.1)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous).comp (e q.2)

#print axioms PairedWords.Samples
#print axioms PairedWords.parts
#print axioms PairedWords.good_parts
#print axioms PairedWords.points
#print axioms PairedWords.pointMap
#print axioms PairedWords.point_cont

end PairedWords
end

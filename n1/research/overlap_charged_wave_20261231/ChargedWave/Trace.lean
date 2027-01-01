import ChargedWave.Free

/-! Only the trace of the two equal-chirality entries is tested. An antisymmetric change in those diagonal entries is invisible. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (v w : V)

def diagError (α δ : ℝ) : ℂ := (F v v + F w w) - (↑α - ↑δ : ℂ)
def pairError (α δ : ℝ) : ℂ := F v w - (↑α + ↑δ : ℂ) / 2

theorem three_errors (α δ : ℝ) :
    let x := channels F (v+w) (v-w)
    let r := diagError F v w α δ
    let s := pairError F v w α δ
    let t := pairError F w v α δ
    (x.plus - ↑(2*α:ℝ) = r + s + t) ∧
    (x.minus - ↑(2*δ:ℝ) = -r + s + t) ∧ (x.skew = 2 * (s - t)) := by
  simp only [channels, diagError, pairError, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  constructor
  · ring
  constructor <;> ring

def TraceTest (α δ ε : ℝ) : Prop :=
  ‖diagError F v w α δ‖ + ‖pairError F v w α δ‖ + ‖pairError F w v α δ‖ ≤ ε

theorem near_of_trace {α δ ε : ℝ} (p : TraceTest F v w α δ ε) :
    Near (channels F (v+w) (v-w)) α δ ε := by
  obtain ⟨a,b,c⟩ := three_errors F v w α δ
  refine ⟨?_,?_,?_⟩
  · rw [a]
    exact (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans p)
  · rw [b]
    refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
    rw [norm_neg]
    exact p
  · rw [c, norm_mul, Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_sub_le _ _).trans
    exact (add_le_add_right (le_add_of_nonneg_left (norm_nonneg _)) _).trans p

end ChargedWave

#print axioms ChargedWave.three_errors
#print axioms ChargedWave.near_of_trace

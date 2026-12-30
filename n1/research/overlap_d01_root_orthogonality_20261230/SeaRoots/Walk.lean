import SeaRoots.Labels

/-! Paths with actual sites and endpoint types. Joining and reversing paths do not require any freshness or disjointness hypotheses. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

inductive Walk : Site n → Site n → Type where
  | idle (x : Site n) : Walk x x
  | edge (x : Site n) (μ : Fin 4) : Walk x (advance x μ)
  | rev {x y : Site n} (p : Walk x y) : Walk y x
  | join {x y z : Site n} (p : Walk x y) (q : Walk y z) : Walk x z

variable {x y : Site n}

def readPath (U : Config n) : {x y : Site n} → Walk x y → SU2
  | _, _, .idle _ => 1
  | _, _, .edge a μ => U (a,μ)
  | _, _, .rev p => (readPath U p)⁻¹
  | _, _, .join p q => readPath U p * readPath U q

def boundary : {x y : Site n} → Walk x y → ℂ
  | _, _, .idle _ => 1
  | _, _, .edge a μ => spinSeam a μ
  | _, _, .rev p => boundary p
  | _, _, .join p q => boundary p * boundary q

theorem boundary_unit (p : Walk x y) : ‖boundary p‖ = 1 := by
  induction p with
  | idle => simp [boundary]
  | edge => simp only [boundary,spinSeam]; split <;> simp
  | rev p ih => exact ih
  | join p q hp hq => rw [boundary,norm_mul,hp,hq,one_mul]

theorem read_cont (p : Walk x y) : Continuous (fun U => readPath U p) := by
  induction p with
  | idle => exact continuous_const
  | edge a μ => exact continuous_apply (a,μ)
  | rev p ih => exact ih.inv
  | join p q hp hq => exact hp.mul hq

theorem endpoints (g : Frames n) (U : Config n) (p : Walk x y) :
    readPath (gauge g U) p = g x * readPath U p * (g y)⁻¹ := by
  induction p with
  | idle => simp [readPath]
  | edge => rfl
  | rev p ih => rw [readPath,ih,readPath,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  | join p q hp hq => rw [readPath,hp,hq,readPath]; group

#print axioms XuGap.SeaRoots.Walk
#print axioms XuGap.SeaRoots.readPath
#print axioms XuGap.SeaRoots.boundary
#print axioms XuGap.SeaRoots.boundary_unit
#print axioms XuGap.SeaRoots.read_cont
#print axioms XuGap.SeaRoots.endpoints

end XuGap.SeaRoots

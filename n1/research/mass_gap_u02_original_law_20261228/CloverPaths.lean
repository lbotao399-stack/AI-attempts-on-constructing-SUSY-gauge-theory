import XuGap.PlaquetteFlags

/-!
# Gauge covariance of all four original clover leaves

The end frame is transported even along a backward edge and at
a periodic wrap. There is no spin seam on these gauge paths.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

variable {n : ℕ} [NeZero n]

theorem advance_retreat (x : Site n) (i : Fin 4) : advance (retreat x i) i = x := by
  fin_cases i <;> simp [advance,retreat]

theorem advance_retreat_comm (x : Site n) (i j : Fin 4) :
    advance (retreat x i) j = retreat (advance x j) i := by
  have e := congrArg (fun y => retreat y i) (advance_comm (retreat x i) i j)
  simpa only [advance_retreat,retreat_advance] using e.symm

theorem retreat_comm (x : Site n) (i j : Fin 4) :
    retreat (retreat x i) j = retreat (retreat x j) i := by
  have e := advance_retreat_comm (retreat x j) i j
  rw [advance_retreat] at e
  rw [← e,retreat_advance]

def pathEnd : Site n → List Step → Site n
  | x, [] => x
  | x, s::l => pathEnd (move x s) l

theorem clover_end (x : Site n) (i j : Fin 4) (p : Fin 4) :
    pathEnd x (cloverLeaves i j p) = x := by
  fin_cases p <;> simp [cloverLeaves,pathEnd,move]
  · rw [advance_comm x i j,retreat_advance,retreat_advance]
  · rw [← advance_retreat_comm,retreat_advance,advance_retreat]
  · rw [retreat_comm x i j,advance_retreat,advance_retreat]
  rw [advance_retreat_comm,advance_retreat,retreat_advance]

theorem originalChange_edge (G : Site n → SU2) (U : Config n) (x : Site n) (s : Step) :
    edge (originalChange G U) x s =
      fundamental (G x) * edge U x s * star (fundamental (G (move x s))) := by
  unfold edge move
  split
  · simp only [originalChange,fund_mul,fund_inv]
  simp only [originalChange,advance_retreat,fund_mul,fund_inv,Matrix.star_mul,star_star,Matrix.mul_assoc]

theorem originalChange_path (G : Site n → SU2) (U : Config n) (x : Site n) (l : List Step) :
    holonomy (originalChange G U) x l =
      fundamental (G x) * holonomy U x l * star (fundamental (G (pathEnd x l))) := by
  induction l generalizing x with
  | nil => rw [holonomy,holonomy,pathEnd,mul_one,fund_unitaryR]
  | cons s l ih =>
    rw [holonomy,holonomy,pathEnd,originalChange_edge,ih]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (star (fundamental _)) (fundamental _),fund_unitaryL,mul_one]

theorem originalChange_clover (G : Site n → SU2) (U : Config n) (x : Site n) (i j : Fin 4) :
    clover (originalChange G U) x i j =
      fundamental (G x) * clover U x i j * star (fundamental (G x)) := by
  simp only [clover,originalChange_path,clover_end,Matrix.star_mul,star_star,
    Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,mul_sub,sub_mul,Matrix.mul_assoc]

end XuGap

#print axioms XuGap.advance_retreat
#print axioms XuGap.advance_retreat_comm
#print axioms XuGap.retreat_comm
#print axioms XuGap.clover_end
#print axioms XuGap.originalChange_edge
#print axioms XuGap.originalChange_path
#print axioms XuGap.originalChange_clover

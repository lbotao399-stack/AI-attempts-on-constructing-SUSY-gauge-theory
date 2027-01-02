import PatchGap.Ends
import PatchGap.Curl

/-! Convert signed torus directions into the ordered stored-link list, including the predecessor on a negative step. No endpoints or repeated reads are dropped. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851

def letter (x : Site n) : Step → Link n × Bool
  | .inl i => ((x,i),true)
  | .inr i => ((retreat x i,i),false)

def letters (x : Site n) : List Step → List (Link n × Bool)
  | [] => []
  | f :: p => letter x f :: letters (stepEnd x f) p

theorem letters_length (x : Site n) (p : List Step) :
    (letters x p).length = p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons f p ih => simp [letters,ih]

theorem letters_reads (x : Site n) (p : List Step) :
    (letters x p).map Prod.fst = pathReads x p := by
  induction p generalizing x with
  | nil => rfl
  | cons f p ih => cases f <;> simp [letters,letter,pathReads,stepRead,ih]

theorem letters_path (x : Site n) (p : List Step) :
    path (letters x p) x (endSigned x p) := by
  induction p generalizing x with
  | nil => rfl
  | cons f p ih =>
    cases f <;> simp only [letters,letter,path,start,finish,ite_true,ite_false,
      Bool.false_eq_true,advance_retreat,endSigned,stepEnd] <;> exact ⟨trivial,ih _⟩

theorem flat_signed (x : Site n) (p : List Step) (z : Coordinate n) (c : Fin 3) :
    coord c (linear 1 z (letters x p)) = sumSigned (spike c z) x p := by
  induction p generalizing x with
  | nil => exact map_zero _
  | cons f p ih =>
    cases f <;> simp [letters,letter,linear,flat_word,flat_step,value,fund_one,impulse_entry,
      sumSigned,stepVal,ih]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.letter
#print axioms XuGap.PatchGap.letters
#print axioms XuGap.PatchGap.letters_length
#print axioms XuGap.PatchGap.letters_reads
#print axioms XuGap.PatchGap.letters_path
#print axioms XuGap.PatchGap.flat_signed

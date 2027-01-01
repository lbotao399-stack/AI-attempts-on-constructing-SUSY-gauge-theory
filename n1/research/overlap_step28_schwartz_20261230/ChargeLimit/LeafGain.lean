import ChargeLimit.LeafTile
import ChargeLimit.LeafDerivative
import ChargeLimit.WhitneyForce

/-! Uniform second-difference error against the centered coarse clover. Each translated strip retains a coarse derivative. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

lemma size_minus (f : Scalar N) : size (-f) = size f := by simp [size,mass]

lemma size_sub (f g : Scalar N) : size (f-g) ≤ size f + size g := by
  rw [sub_eq_add_neg]
  exact (size_add _ _).trans_eq (by rw [size_minus])

def readClover (A : Edges N) (i j : Fin 4) : Scalar N :=
  (4:ℝ) • Tree.sample (minimizing N A) i j

theorem gain (A : Edges N) (i j : Fin 4) :
    size (readClover A i j - centered (curl A) i j) ≤
      2048 * total (lapFaces (curl A)) := by
  have he : (4:ℝ) • Tree.sample (defect A) i j =
      -(readClover A i j - centered (curl A) i j) := by
    rw [defect,sample_sub,smul_sub,sample_spread,neg_sub,readClover]
  rw [← size_minus,← he,two_strips (defect_mem A)]
  refine (size_sub _ _).trans ?_
  exact (add_le_add (one_strip _ _ _ _ _ _) (one_strip _ _ _ _ _ _)).trans_eq (by ring)

lemma curl_lap (A : Edges N) : lapFaces (curl A) = curl (lapEdges A) := by
  funext i j
  simp only [lapFaces,curl,lapEdges,lap_diff]
  exact map_sub (operator N) _ _

theorem mode (A : Edges N) (i j : Fin 4) {q : ℝ} (h : lapEdges A = q • A) :
    size (readClover A i j - centered (curl A) i j) ≤ 2048 * |q| * total (curl A) := by
  have he : curl (q • A) = q • curl A := map_smul (exterior N) q A
  have hh : total (q • curl A) = |q| * total (curl A) := by
    rw [total,← self,scale_left,scale_right,self,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
    rfl
  exact (gain A i j).trans_eq (by rw [curl_lap,h,he,hh,mul_assoc])

end ChargeLimit.Whitney

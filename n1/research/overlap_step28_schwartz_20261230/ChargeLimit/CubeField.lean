import ChargeLimit.CubePairSum
import ChargeLimit.CubeContract
import ChargeLimit.CloverCurrent

/-! The normalizer acts on the actual 24 clover coordinates
of the observable. No evaluation of a path integral occurs here. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
variable {N : ℕ+}
open Physical.Frames (block)

def data (x : Lattice N) (U : GaugeField (N*2)) (p : Input) :=
  Clover.letter x p.1.val.1 p.1.val.2 p.2 U

lemma letter_zero (x : Lattice N) (U : GaugeField (N*2)) (r a : Fin 4) :
    Clover.letter x r r a U = 0 := by
  simp [Clover.letter,Clover.strength,Clover.self_zero]

lemma letter_flip (x : Lattice N) (U : GaugeField (N*2)) (r s a : Fin 4) :
    Clover.letter x s r a U = -Clover.letter x r s a U := by
  simp only [Clover.letter,Clover.strength,Clover.alternating U (fineSite x) r s,
    neg_smul,Finset.sum_neg_distrib]

lemma combo_entry (c : Bool) (z y : ℂ) (h : r ≠ s) (μ : Fin 4) (a : Fin 2) (t : Fin 4) :
    combo c z y μ r s (idx c a) t =
      block z y (gamma r) (gamma s) (gamma μ) (idx c a) t := by
  rw [combo_apply,S_off c μ h,T_off c μ h]
  simp only [block,Matrix.add_apply,Matrix.smul_apply,proj,diagonal_mul,mask,side_idx,
    if_true,one_mul]

def term (x : Lattice N) (U : GaugeField (N*2)) (c : Bool) (z y : ℂ)
    (μ : Fin 4) (a : Fin 2) (r s : Fin 4) :=
  ∑ t, combo c z y μ r s (idx c a) t • Clover.letter x r s t U

lemma term_symmetric (x : Lattice N) (U : GaugeField (N*2)) (c : Bool) (z y : ℂ)
    (μ : Fin 4) (a : Fin 2) (r s : Fin 4) :
    term x U c z y μ a s r = term x U c z y μ a r s := by
  simp only [term,(combo_current c z y).skew μ r s,Matrix.neg_apply,
    letter_flip x U r s,neg_smul,smul_neg,neg_neg]

end ChargeLimit.Cube

import ReadingFit.Taylor
import ReadingFit.Reach

/-! Bands (4) on each measured or smooth cover, with the convolution order and the normalization linked to the choice of cover. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

inductive Kernel | measured | smooth
def Kernel.power : Kernel → ℕ
  | .measured => 1
  | .smooth => 4

def Kernel.transfer (M : ℕ) : Kernel → ℝ
  | .measured => 2 / ((M:ℝ)+1)
  | .smooth => 1 / (M:ℝ)

variable (K : Kernel) (M : ℕ) [NeZero M]

theorem Kernel.transfer_pos : 0 < K.transfer M := by
  have : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  cases K <;> unfold transfer <;> positivity

def physical : Vector4 → SpinMat := band M K.power (K.transfer M)
def table : Symbol := coeffs (physical K M)

theorem physical_smooth (i k : Fin 4) : ContDiffAt ℝ ∞ (fun p => physical K M p i k) 0 :=
  smooth_entry M K.power _ (K.transfer_pos M).ne' i k

theorem physical_punctured :
    ∀ᶠ p in 𝓝[≠] (0:Vector4),
      physical K M p = naive (aliasSum M K.power (K.transfer M) p) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (cube_mem M),self_mem_nhdsWithin] with p h e
  exact true_formula _ _ _ _ (low_positive h e).ne'

theorem physical_origin : AtOrigin (table K M) := by
  intro i k
  rw [table,value_coeff]
  exact minus _ _ _ _ _

theorem physical_first (μ i k : Fin 4) :
    table K M (first μ) i k = vertex μ i k / (2*(M:ℂ)*K.transfer M) := by
  rw [table,one_coeff]
  exact (first_entry M K.power _ (K.transfer_pos M).ne' μ i k).deriv

theorem physical_onto (d : ℕ) :
    (through d).map (project (table K M)) = through d :=
  (physical_origin K M).onto d

end ReadingFit

#print axioms ReadingFit.Kernel.transfer_pos
#print axioms ReadingFit.physical_smooth
#print axioms ReadingFit.physical_punctured
#print axioms ReadingFit.physical_origin
#print axioms ReadingFit.physical_first
#print axioms ReadingFit.physical_onto

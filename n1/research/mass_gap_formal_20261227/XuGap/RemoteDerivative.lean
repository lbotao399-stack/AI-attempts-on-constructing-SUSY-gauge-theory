import XuGap.ShiftReading
import XuGap.AverageLocal

/-!
# Ordinary derivative locality from an open spacelike margin

First differentiate matrix elements of a local commutation
relation in each of the four directions. The remote reading
preserves the smooth domain and is symmetric there. The same
conclusion follows for the complex Pauli expansion by linearity.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric
variable {r K : ℝ} (A B : LocalReading X.fields.susy X.fields.grade r K)

theorem ContinuumSector.read_flip (u : S.resolution.smooth) (w : H) :
    ⟪(B.act u:H),w⟫_ℂ = ⟪(u:H),B.op w⟫_ℂ := by
  have hs : ContinuousLinearMap.adjoint B.op u = (B.act u : H) := by
    apply sub_eq_zero.mp
    apply S.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
    intro v
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,B.agrees,sub_eq_zero]
    exact (B.symmetric u v).symm
  rw [← hs,ContinuousLinearMap.adjoint_inner_left]

theorem ContinuumSector.differentiate_local (j : Fin 4)
    (hc : ∀ᶠ t : ℝ in 𝓝 0, Commute (S.transport (t • axis j) A.op) B.op) :
    Commute (oddDiff (X.fields.susy.P j) A.act) B.act := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro u
  have h := X.weak_diff j A.op A.act A.agrees u (B.act v)
  have k := X.weak_diff j A.op A.act A.agrees (B.act u) v
  have he : (fun t : ℝ => ⟪(u:H),S.transport (t • axis j) A.op (B.act v)⟫_ℂ) =ᶠ[𝓝 0]
      (fun t : ℝ => ⟪(B.act u:H),S.transport (t • axis j) A.op v⟫_ℂ) := by
    filter_upwards [hc] with t ht
    rw [X.read_flip,← B.agrees,← ContinuousLinearMap.mul_apply,ht.eq,
      ContinuousLinearMap.mul_apply]
  have ht := mul_left_cancel₀ Complex.I_ne_zero (h.unique (k.congr_of_eventuallyEq he))
  rw [X.read_flip,B.agrees] at ht
  rw [inner_sub_right,sub_eq_zero]
  exact ht

def localDirections {D : Submodule ℂ H} (a b : Module.End ℂ D) :
    Submodule ℂ (Module.End ℂ D) where
  carrier := {q | Commute (oddDiff q a) b}
  zero_mem' := by simp [oddDiff]
  add_mem' := by
    intro p q hp hq
    have he : oddDiff (p+q) a = oddDiff p a + oddDiff q a := by
      simp only [oddDiff,add_mul,mul_add]
      abel
    change Commute (oddDiff (p+q) a) b
    rw [he]
    exact Commute.add_left hp hq
  smul_mem' := by
    intro c p hp
    change Commute (oddDiff p a) b at hp
    change oddDiff (c • p) a * b = b * oddDiff (c • p) a
    rw [show oddDiff (c • p) a = c • oddDiff p a by
      simp only [oddDiff,smul_mul_assoc,mul_smul_comm,smul_sub]]
    rw [smul_mul_assoc,mul_smul_comm,hp.eq]

theorem ContinuumSector.local_momentum (z : ℂ)
    (hc : ∀ j : Fin 4, ∀ᶠ t : ℝ in 𝓝 0, Commute (S.transport (t • axis j) A.op) B.op) :
    Commute (oddDiff (X.fields.susy.spinP z) A.act) B.act := by
  let M := localDirections A.act B.act
  have h (j : Fin 4) : X.fields.susy.P j ∈ M := X.differentiate_local A B j (hc j)
  have hb (i j : Fin 2) : bispinor X.fields.susy.P i j ∈ M := by
    unfold bispinor
    split
    · split
      · exact M.add_mem (h 0) (h 3)
      · exact M.sub_mem (h 0) (h 3)
    · split
      · exact M.sub_mem (h 1) (M.smul_mem _ (h 2))
      · exact M.add_mem (h 1) (M.smul_mem _ (h 2))
  exact M.add_mem (M.add_mem (M.add_mem (hb 0 0) (M.smul_mem _ (hb 0 1)))
    (M.smul_mem _ (hb 1 0))) (M.smul_mem _ (hb 1 1))

#print axioms XuGap.ContinuumSector.read_flip
#print axioms XuGap.ContinuumSector.differentiate_local
#print axioms XuGap.ContinuumSector.local_momentum

end XuGap

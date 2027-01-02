import ExactContacts.ReadLocal
import ExactContacts.BlockTranslation

/-!
# Uniform locality for all candidate counterterms at fixed dimension
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {x : Site n} {U V : Config n}

theorem Agree.letter (e : Agree k x U V) (p : Factor) (a : ℝ) (h : p.1.weight/2+2 ≤ k) :
    scalarPart (polyAt a U x (FreeAlgebra.ι ℂ p)) =
      scalarPart (polyAt a V x (FreeAlgebra.ι ℂ p)) := by
  simp only [polyAt,FreeAlgebra.lift_ι_apply,map_smul]
  congr 1
  rcases p with ⟨(_|_),_⟩
  · simp only [Letter.weight] at h
    simp only [factorAt,AlgHom.commutes]
    exact e.jet_value (Near.same x) _ (by omega) _ _ _
  simp only [factorAt,LatticeGap.row,map_sum,map_smul,scalar_letter,smul_zero]

theorem Agree.at_word (e : Agree k x U V) (a : ℝ) (l : List Factor)
    (h : wordWeight l/2+2 ≤ k) :
    scalarPart (polyAt a U x (word l)) = scalarPart (polyAt a V x (word l)) := by
  induction l with
  | nil => simp [word]
  | cons p ps ih =>
    have b : word (p::ps) = FreeAlgebra.ι ℂ p * word ps := by simp [word]
    have j : wordWeight (p::ps) = p.1.weight + wordWeight ps := by simp [wordWeight]
    rw [j] at h
    simp only [b,map_mul,e.letter p a (by omega),ih (by omega)]

theorem raw_support (a : ℝ) (x : Site n) {P : Raw} (h : P ∈ rawDim d)
    (b : d/2+2 ≤ k) :
    Supported (region x k) fun U => scalarPart (polyAt a U x P) := by
  intro U V v
  induction h using Submodule.span_induction with
  | mem P w =>
    obtain ⟨l,_,j,rfl⟩ := w
    exact Agree.at_word v a l (by omega)
  | zero => simp
  | add P Q _ _ s r => simp only [map_add,s,r]
  | smul z P _ s => simp only [map_smul,s]

theorem Agree.face (e : Agree k x U V) (h : 4 ≤ k) :
    fourFaces U x 0 1 = fourFaces V x 0 1 := by
  have a (j : Fin 4) := e.loop (Near.same x) (cloverLeaves 0 1 j)
    (by rw [show (cloverLeaves 0 1 j).length = 4 by fin_cases j <;> rfl];omega)
  simp only [←face_sum,a]

end ExactContacts.Fluctuation

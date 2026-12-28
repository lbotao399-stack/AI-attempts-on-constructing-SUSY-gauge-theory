import XuGap.ReplicaMarks
import XuGap.ReplicaRotation

/-!
# Rotating products of differences of complete marks

Each step uses the exact response on simple bivectors, including
when the common form is singular.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*}

abbrev ReplicaProbe (I : Type*) := (I → ℂ) × (I → ℂ)
abbrev ReplicaTest (I : Type*) := CBlock (I ⊕ I) → ℂ

def doubleProbe {N : ℕ} (o : I ≃ Fin N) : ReplicaTest I :=
  fun A => slotWord (jointOrder o) A (0 : Matrix (Fin 0) (I ⊕ I) ℂ)

def markDiagonal (p : ReplicaProbe I) (F : ReplicaTest I) : ReplicaTest I :=
  fun A => -Complex.I * (wedgeStep (repL p.1) (repL p.2) F A -
                         wedgeStep (repR p.1) (repR p.2) F A)

def markCross (p : ReplicaProbe I) (F : ReplicaTest I) : ReplicaTest I :=
  fun A => -Complex.I * (wedgeStep (repL p.1) (repR p.2) F A -
                         wedgeStep (repL p.2) (repR p.1) F A)

def markSeries {N : ℕ} (o : I ≃ Fin N)
    (mark : ReplicaProbe I → ReplicaTest I → ReplicaTest I)
    (l : List (ReplicaProbe I)) : ReplicaTest I :=
  l.foldr mark (doubleProbe o)

variable [Fintype I] [DecidableEq I] {N : ℕ}

theorem cross_response (o : I ≃ Fin N) (hn : 0 < N) (l : List (ReplicaProbe I)) :
    exteriorResponse (markSeries o markCross l) := by
  unfold markSeries
  induction l with
  | nil => exact slotResponse (jointOrder o) (by omega) _
  | cons p _ ih => exact ((ih.step _ _).sub (ih.step _ _)).scale _

theorem doubleProbe_change (o : I ≃ Fin N) (hn : 0 < N) (A Y : CBlock (I ⊕ I)) :
    doubleProbe o (Yᵀ * A * Y) = doubleProbe o A * Y.det := by
  simpa only [doubleProbe,Matrix.zero_mul] using
    slotWord_change (jointOrder o) (by omega) A Y (0 : Matrix (Fin 0) (I ⊕ I) ℂ)

omit [DecidableEq I] in
theorem pull_step {F G : ReplicaTest I} {Y : CBlock (I ⊕ I)}
    (h : ∀ A, F A = G (Yᵀ * A * Y)) (A : CBlock (I ⊕ I)) (u v : I ⊕ I → ℂ) :
    wedgeStep u v F A = wedgeStep (u ᵥ* Y) (v ᵥ* Y) G (Yᵀ * A * Y) := by
  rw [wedgeStep,wedgeStep,h,h,mul_add,add_mul,exterior_pull]

theorem pull_replica {F G : ReplicaTest I}
    (h : ∀ A, F A = G ((replicaRotation I)ᵀ * A * replicaRotation I))
    (hg : exteriorResponse G) (p : ReplicaProbe I) (A : CBlock (I ⊕ I)) :
    markDiagonal p F A =
    markCross p G ((replicaRotation I)ᵀ * A * replicaRotation I) := by
  obtain ⟨L,hL⟩ := hg ((replicaRotation I)ᵀ * A * replicaRotation I)
  rw [markDiagonal,markCross,pull_step h,pull_step h,hL,hL,hL,hL,
    ← map_sub,← map_sub,← exterior_pull,← exterior_pull,← sub_mul,← mul_sub,
    exterior_diagonal,exterior_cross,replicaRotation_opposite]

theorem diagonal_eq_cross (o : I ≃ Fin N) (hn : 0 < N) (l : List (ReplicaProbe I))
    (A : CBlock I) :
    markSeries o markDiagonal l (jointForm A A) = markSeries o markCross l (jointForm A A) := by
  have h : ∀ M, markSeries o markDiagonal l M =
      markSeries o markCross l ((replicaRotation I)ᵀ * M * replicaRotation I) := by
    induction l with
    | nil =>
      intro M
      simp only [markSeries,List.foldr_nil,doubleProbe_change o hn,replicaRotation_det,mul_one]
    | cons p l ih =>
      intro M
      exact pull_replica ih (cross_response o hn l) p M
  rw [h,replicaRotation_same]

end XuGap

#print axioms XuGap.cross_response
#print axioms XuGap.doubleProbe_change
#print axioms XuGap.pull_step
#print axioms XuGap.pull_replica
#print axioms XuGap.diagonal_eq_cross

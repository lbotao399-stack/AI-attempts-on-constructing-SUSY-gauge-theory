import XuGap.ChartMoments
import XuGap.MovingDerivative
import XuGap.HookOrientation

/-!
# Translation generators for arbitrary homogeneous spinors

Each matrix entry is a bounded spectral integral. The contraction
on a real ray has exactly the sign of the physical spectral wave.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


def ReadsSymbol (A : H →L[ℂ] H) (f : FourMomentum → ℂ) : Prop :=
  BoundedSymbol f ∧ S.read f = A

variable {S} {A B : H →L[ℂ] H} {f g : FourMomentum → ℂ}

theorem ReadsSymbol.add (a : ReadsSymbol S A f) (b : ReadsSymbol S B g) :
    ReadsSymbol S (A+B) (fun p => f p + g p) := by
  have h := S.sub (a.1.plus b.1) b.1
  simp only [add_sub_cancel_right] at h
  exact ⟨a.1.plus b.1,by rw [← a.2,← b.2]; exact sub_eq_iff_eq_add.mp h.symm⟩

theorem ReadsSymbol.sub (a : ReadsSymbol S A f) (b : ReadsSymbol S B g) :
    ReadsSymbol S (A-B) (fun p => f p - g p) :=
  ⟨a.1.diff b.1,by rw [S.sub a.1 b.1,a.2,b.2]⟩

theorem ReadsSymbol.smul (a : ReadsSymbol S A f) (z : ℂ) :
    ReadsSymbol S (z • A) (fun p => z * f p) :=
  ⟨a.1.scale z,by rw [S.scale z a.1,a.2]⟩

theorem readSpin {a : Fin 2 → H →L[ℂ] H} {d : Fin 2 → FourMomentum → ℂ}
    (h : ∀ i, ReadsSymbol S (a i) (d i)) (z : WeylPair) :
    ReadsSymbol S (spinEval z a) (fun p => spinEval z (fun i => d i p)) :=
  ((h 0).smul (z 0)).add ((h 1).smul (z 1))

def pauliSymbol (e : ℝ) (i j : Fin 2) (p : FourMomentum) :=
  pauliEntry (fun k => momentumSymbol k e p) i j

theorem JointSpectrum.read_pauli (J : JointSpectrum H) (e : ℝ) (i j : Fin 2) :
    ReadsSymbol J (J.pauli e i j) (pauliSymbol e i j) := by
  have a (k) : ReadsSymbol J (J.axisMoment k e) (momentumSymbol k e) :=
    ⟨momentum_bounded k e,rfl⟩
  fin_cases i <;> fin_cases j
  · exact (a 0).add (a 3)
  · exact (a 1).sub ((a 2).smul Complex.I)
  · exact (a 1).add ((a 2).smul Complex.I)
  · exact (a 0).sub (a 3)

def raySymbol (e : ℝ) (u : WeylPair) (p : FourMomentum) :=
  spinEval u fun i => spinEval (conj u) fun j => pauliSymbol e i j p

def JointSpectrum.rayMoment (J : JointSpectrum H) (e : ℝ) (u : WeylPair) :=
  spinEval u fun i => spinEval (conj u) (J.pauli e i)

theorem JointSpectrum.read_ray (J : JointSpectrum H) (e : ℝ) (u : WeylPair) :
    ReadsSymbol J (J.rayMoment e u) (raySymbol e u) :=
  readSpin (fun i => readSpin (J.read_pauli e i) (conj u)) u

theorem JointSpectrum.ray_direction (J : JointSpectrum H) (e : ℝ) (u : WeylPair) :
    DirectionSymbol e (spinRay u) (raySymbol e u) := by
  refine ⟨(J.read_ray e u).1,?_⟩
  intro p hp
  have hc (j : Fin 4) : jointVector p j = component j p := by
    cases j using Fin.cases
    · rw [component_zero]
      rfl
    · rw [component_succ]
      rfl
  rw [spinRay_pair]
  by_cases he : p.1 ≤ e <;> simp [raySymbol,spinEval,pauliSymbol,pauliEntry,spinSymbol,
    momentumSymbol,energySymbol,hp,he,hc]
  ring

#print axioms XuGap.ReadsSymbol.add
#print axioms XuGap.ReadsSymbol.sub
#print axioms XuGap.ReadsSymbol.smul
#print axioms XuGap.readSpin
#print axioms XuGap.JointSpectrum.read_pauli
#print axioms XuGap.JointSpectrum.read_ray
#print axioms XuGap.JointSpectrum.ray_direction

end XuGap

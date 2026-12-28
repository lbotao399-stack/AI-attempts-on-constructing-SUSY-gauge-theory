import XuGap.LegImage

/-!
# Physical covariance as an equality between finite-energy matrix elements

There is no relation between the two energy cutoffs except that
they contain their respective external vectors.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}

def SliceTurn (A : LorentzAction S L) (g : L) (e : GapScale) (z : ℂ)
    (D Y : ℝ → H →L[ℂ] H) : Prop :=
  ∀ {b c : ℝ} {u v : H}, 0 < b → 0 < c → FiniteLeg S e b u → FiniteLeg S e b v →
    FiniteLeg S e c ((A.motion g).W u) → FiniteLeg S e c ((A.motion g).W v) →
    ⟪(A.motion g).W u,Y c ((A.motion g).W v)⟫_ℂ = z * ⟪u,D b v⟫_ℂ

def boostFactor (E j : ℝ) : ℂ := ↑(Real.exp (Real.log (1/E)*j))

theorem SliceTurn.read (h : SliceTurn A g e z D Y) (u v : S.resolution.smooth) :
    S.finiteRead e Y (A.transform g u) (A.transform g v) =
      z * S.finiteRead e D u v := by
  have ht := A.legs_iff (e := e) (u := (u:H)) (v := (v:H)) g
  change S.legs e (A.transform g u) (A.transform g v) ↔ S.legs e u v at ht
  by_cases k : S.legs e u v
  · have m := ht.mpr k
    rw [JointSpectrum.finiteRead,JointSpectrum.finiteRead,dif_pos k,dif_pos m]
    exact h k.choose_spec.1 m.choose_spec.1 k.choose_spec.2.1 k.choose_spec.2.2
      m.choose_spec.2.1 m.choose_spec.2.2
  rw [JointSpectrum.finiteRead,JointSpectrum.finiteRead,dif_neg k,dif_neg (mt ht.mp k),mul_zero]

theorem SliceTurn.boost {E j : ℝ} {B : AdaptedBoost A E}
    (h : SliceTurn A B.g e (boostFactor E j) D Y) :
    BoostEntry B j (S.finiteRead e D) (S.finiteRead e Y) := h.read

theorem boostFactor_add (E j k : ℝ) :
    boostFactor E (j+k) = boostFactor E j * boostFactor E k := by
  rw [boostFactor,boostFactor,boostFactor,mul_add,Real.exp_add,Complex.ofReal_mul]

#print axioms XuGap.SliceTurn.read
#print axioms XuGap.SliceTurn.boost
#print axioms XuGap.boostFactor_add

end XuGap

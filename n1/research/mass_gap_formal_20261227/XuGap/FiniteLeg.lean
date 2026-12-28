import XuGap.CornerCoherence
import XuGap.MomentumAction

/-!
# Two external finite-energy vectors

A coherent family defines an unambiguous matrix element on all
finite bands. The auxiliary extension by zero off this union is
only used for the entry tests. It is never used as a linear form.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}

def FiniteLeg (S : JointSpectrum H) (e : GapScale) (b : ℝ) (u : H) :=
  S.cut (b*e) u = u

theorem FiniteLeg.cut (S : JointSpectrum H) (e : GapScale) (b : ℝ) (u : H) :
    FiniteLeg S e b (S.cut (b*e) u) :=
  DFunLike.congr_fun (S.nested le_rfl) u

theorem FiniteLeg.enlarge (h : FiniteLeg S e b u) (a : b ≤ c) : FiniteLeg S e c u := by
  have hp := mul_le_mul_of_nonneg_right a e.property.1.le
  unfold FiniteLeg at *
  calc
    _ = S.cut (c*e) (S.cut (b*e) u) := congrArg _ h.symm
    _ = u := by
      have hk : S.cut (c*e) * S.cut (b*e) = S.cut (b*e) * S.cut (c*e) :=
        (S.cut_comm (energySymbol_bounded (c*e)) _).eq
      rw [← ContinuousLinearMap.mul_apply,hk,S.nested hp,h]

theorem CoherentSlice.value (h : CoherentSlice S e D) (hb : 0 < b) (hc : b ≤ c)
    (hu : FiniteLeg S e b u) (hv : FiniteLeg S e b v) :
    ⟪u,D b v⟫_ℂ = ⟪u,D c v⟫_ℂ := by
  unfold FiniteLeg at hu hv
  rw [← h hb hc,compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← (S.cut_band _).hermitian,hu,hv]

theorem CoherentSlice.agrees (h : CoherentSlice S e D) (hb : 0 < b) (hc : 0 < c)
    (hu : FiniteLeg S e b u) (hv : FiniteLeg S e b v)
    (wu : FiniteLeg S e c u) (wv : FiniteLeg S e c v) :
    ⟪u,D b v⟫_ℂ = ⟪u,D c v⟫_ℂ :=
  (le_total b c).elim (fun a => h.value hb a hu hv) fun a => (h.value hc a wu wv).symm

def JointSpectrum.legs (S : JointSpectrum H) (e : GapScale) (u v : H) : Prop :=
  ∃ b, 0 < b ∧ FiniteLeg S e b u ∧ FiniteLeg S e b v

def JointSpectrum.finiteRead (S : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H)
    (u v : S.resolution.smooth) : ℂ :=
  if h : S.legs e u v then ⟪(u:H),D h.choose (v:H)⟫_ℂ else 0

#print axioms XuGap.FiniteLeg.cut
#print axioms XuGap.FiniteLeg.enlarge
#print axioms XuGap.CoherentSlice.value
#print axioms XuGap.CoherentSlice.agrees

end XuGap

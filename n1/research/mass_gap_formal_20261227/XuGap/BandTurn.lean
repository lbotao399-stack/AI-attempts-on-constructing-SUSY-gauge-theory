import XuGap.TurnAlgebra
import XuGap.ChargeFamily

/-!
# Operators preserving finite bands under a tensor transformation

One may test the covariance again after applying a supercharge.
The transformed external vector still lies in the same second band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable {Q R Q' R' : ℝ → H →L[ℂ] H} {w : ℂ}

structure BandTurn (A : LorentzAction S L) (g : L) (w : ℂ)
    (Q Q' : ℝ → H →L[ℂ] H) : Prop where
  source : BandFamily S Q
  target : BandFamily S Q'
  weight : w ≠ 0
  law : ∀ {b c : ℝ} {u : H}, 0 < b → 0 < c → S.cut b u = u →
    S.cut c ((A.motion g).W u) = (A.motion g).W u →
    Q' c ((A.motion g).W u) = w • (A.motion g).W (Q b u)

variable (q : BandTurn A g w Q Q')

theorem BandFamily.input (p : BandFamily S Q) (hb : 0 < b) (u : H) :
    FiniteLeg S e b (Q (b*e) u) :=
  DFunLike.congr_fun (p.left (mul_pos hb e.property.1) le_rfl) u

include q in
theorem BandTurn.charge (hb : 0 < b) (hc : 0 < c) (hu : FiniteLeg S e b u)
    (wu : FiniteLeg S e c ((A.motion g).W u)) :
    Q' (c*e) ((A.motion g).W u) = w • (A.motion g).W (Q (b*e) u) :=
  q.law (mul_pos hb e.property.1) (mul_pos hc e.property.1) hu wu

include q in
theorem BandTurn.fixed (hb : 0 < b) (hc : 0 < c) (hu : FiniteLeg S e b u)
    (wu : FiniteLeg S e c ((A.motion g).W u)) :
    FiniteLeg S e c ((A.motion g).W (Q (b*e) u)) := by
  have hp := q.target.input (e := e) hc ((A.motion g).W u)
  unfold FiniteLeg at hp
  rw [q.charge hb hc hu wu,map_smul] at hp
  exact smul_right_injective H q.weight hp

include q in
theorem BandTurn.scale (a : ℂ) : BandTurn A g w (fun d => a • Q d) (fun d => a • Q' d) where
  source := q.source.scale a
  target := q.target.scale a
  weight := q.weight
  law hb hc hu wu := by
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      q.law hb hc hu wu,map_smul,smul_comm]

#print axioms XuGap.BandFamily.input
#print axioms XuGap.BandTurn.charge
#print axioms XuGap.BandTurn.fixed
#print axioms XuGap.BandTurn.scale

end XuGap

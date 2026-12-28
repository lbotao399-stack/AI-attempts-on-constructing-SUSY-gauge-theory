import XuGap.SpinSymbol

/-!
# The line derivatives of the translated projection are physical

The same scaled real charge squares to the generator of the
direction used in the division on each patch.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {E r : ℝ} {f : FourMomentum → ℂ} {v : Momentum}

theorem DirectionSymbol.right (h : DirectionSymbol E v f) (S : JointSpectrum H) :
    S.read f * S.cut E = S.read f := by
  rw [JointSpectrum.cut,← S.mul h.1 (energySymbol_bounded E)]
  apply S.congr (h.1.product (energySymbol_bounded E)) h.1
  intro p hp
  rw [h.2 p hp]
  by_cases ht : p.1 ≤ E <;> simp [energySymbol,ht]

theorem DirectionSymbol.neg (h : DirectionSymbol E v f) :
    DirectionSymbol E (-v) (fun p => (-1:ℂ) * f p) := by
  refine ⟨h.1.scale _,?_⟩
  intro p hp
  dsimp only
  rw [inner_neg_right,Complex.ofReal_neg,h.2 p hp,neg_one_mul,neg_mul]

variable {ι L : Type*} [Group L] [TopologicalSpace L] [CompleteSpace H]
  (X : ContinuumSector S L ι) (he : 0 < E) (hr : 0 < r) (z : ℂ)

theorem ContinuumSector.null_generator :
    ∃ f : FourMomentum → ℂ, DirectionSymbol E (r • (2:ℝ) • nullChart z) f ∧
      S.read f = X.fields.susy.scaledRealCut z X.energy he hr *
        X.fields.susy.scaledRealCut z X.energy he hr := by
  have hb := X.spin_rep he z
  have h : DirectionSymbol E (nullChart z) (cutSpinSymbol E z) :=
    ⟨hb.1,spinSymbol_pair z⟩
  refine ⟨fun p => ((2:ℂ) * r) * cutSpinSymbol E z p, ⟨hb.1.scale _,?_⟩,?_⟩
  · intro p hp
    dsimp only
    rw [spinSymbol_pair z p hp,real_inner_smul_right,real_inner_smul_right]
    push_cast
    ring
  · let Q := X.fields.susy.scaledRealCut z X.energy he hr
    have hq (u : H) : S.cut E (Q u) = Q u := by
      let a := X.energy.core he.le u
      have ha := X.fields.susy.spin_preserve z X.energy he (X.energy.core_fixed he.le u)
      change S.cut E ((↑(Real.sqrt r) : ℂ) • (X.fields.susy.spin z a : H)) = _
      rw [map_smul,show S.cut E (X.fields.susy.spin z a) = X.fields.susy.spin z a from ha]
      rfl
    apply ContinuousLinearMap.ext
    intro u
    have ha : S.read (cutSpinSymbol E z) (X.energy.core he.le u) = S.read (cutSpinSymbol E z) u :=
      congrArg (fun B : H →L[ℂ] H => B u) (h.right S)
    have hk : S.cut E ((Q * Q) u) = (Q * Q) u := hq (Q u)
    change _ = (Q * Q) u
    rw [S.scale _ hb.1,ContinuousLinearMap.smul_apply,← hk]
    unfold Q
    rw [X.fields.susy.realCut_square,map_smul,hb.2,ha]

#print axioms XuGap.DirectionSymbol.right
#print axioms XuGap.DirectionSymbol.neg
#print axioms XuGap.ContinuumSector.null_generator

end XuGap

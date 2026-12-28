import XuGap.SpectralBands
import XuGap.TimeFrequency

/-!
# Unitary translations from the joint calculus

Strong continuity is obtained on every vector of H by the scalar
dominated convergence theorem. No uniform continuity in operator
norm on the full sector is imposed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

def splitPosition (x : Momentum) : FourMomentum :=
  (x 0, (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => x i.succ))

theorem splitPosition_continuous : Continuous splitPosition := by
  refine Continuous.prodMk (by fun_prop) ?_
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (continuous_pi (fun i => by fun_prop : ∀ i : Fin 3,
      Continuous (fun x : Momentum => x i.succ)))

def translationWave (x p : FourMomentum) : ℂ :=
  timePhase 1 (x.1 * p.1 + ⟪x.2,p.2⟫_ℝ)

theorem translationWave_norm (x p : FourMomentum) : ‖translationWave x p‖ = 1 :=
  timePhase_norm _ _

theorem translationWave_bounded (x : FourMomentum) : BoundedSymbol (translationWave x) :=
  ⟨((timePhase_cont 1).comp (by fun_prop :
    Continuous (fun p : FourMomentum => x.1 * p.1 + ⟪x.2,p.2⟫_ℝ))).measurable,
    1,fun p => (translationWave_norm x p).le⟩

theorem translationWave_add (x y p : FourMomentum) :
    translationWave (x+y) p = translationWave x p * translationWave y p := by
  simp only [translationWave,timePhase, Prod.fst_add,Prod.snd_add,inner_add_left,
    mul_one,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem translationWave_neg (x p : FourMomentum) :
    star (translationWave x p) = translationWave (-x) p := by
  simp only [translationWave,timePhase, Prod.fst_neg,Prod.snd_neg,inner_neg_left,
    mul_one,Complex.star_def, ← Complex.exp_conj,map_mul, Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem translationWave_zero (p : FourMomentum) : translationWave 0 p = 1 := by
  simp [translationWave,timePhase]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

def JointSpectrum.U (x : FourMomentum) := S.read (translationWave x)

theorem JointSpectrum.U_zero : S.U 0 = 1 := by
  rw [JointSpectrum.U, show translationWave 0 = (fun _ => 1) from funext translationWave_zero]
  exact S.one

theorem JointSpectrum.U_add (x y : FourMomentum) : S.U (x+y) = S.U x * S.U y := by
  unfold JointSpectrum.U
  rw [show translationWave (x+y) = (fun p => translationWave x p * translationWave y p)
    from funext (translationWave_add x y)]
  exact S.mul (translationWave_bounded _) (translationWave_bounded _)

theorem JointSpectrum.U_adjoint (x : FourMomentum) (v w : H) :
    ⟪S.U x v,w⟫_ℂ = ⟪v,S.U (-x) w⟫_ℂ := by
  unfold JointSpectrum.U
  rw [S.starLaw (translationWave_bounded _),funext (translationWave_neg x)]

theorem JointSpectrum.unitary (x : FourMomentum) (v : H) : ‖S.U x v‖ = ‖v‖ := by
  have he : ⟪S.U x v,S.U x v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [S.U_adjoint]
    change ⟪v,(S.U (-x) * S.U x) v⟫_ℂ = _
    rw [← S.U_add,neg_add_cancel,S.U_zero]
    rfl
  have h := congrArg (RCLike.re (K := ℂ)) he
  rw [inner_self_eq_norm_sq (𝕜 := ℂ),inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  nlinarith [norm_nonneg (S.U x v),norm_nonneg v]

theorem JointSpectrum.U_strong (v : H) : Continuous (fun x => S.U x v) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply S.strong translationWave (translationWave x) translationWave_bounded
    (translationWave_bounded x) (K := 2)
  · intro a p
    simpa only [translationWave_norm,one_add_one_eq_two] using
      norm_sub_le (translationWave a p) (translationWave x p)
  · intro p
    exact ((timePhase_cont 1).comp (by fun_prop :
      Continuous (fun z : FourMomentum => z.1 * p.1 + ⟪z.2,p.2⟫_ℝ))).tendsto x

theorem JointSpectrum.U_cut (x : FourMomentum) (e : ℝ) :
    Commute (S.U x) (S.cut e) := by
  change S.read _ * S.read _ = S.read _ * S.read _
  rw [← S.mul (translationWave_bounded x) (energySymbol_bounded e),
      ← S.mul (energySymbol_bounded e) (translationWave_bounded x)]
  exact congrArg S.read (funext fun _ => mul_comm _ _)

theorem JointSpectrum.U_smooth (x : FourMomentum) {v : H} (h : v ∈ S.resolution.smooth) :
    S.U x v ∈ S.resolution.smooth := by
  intro r
  obtain ⟨C,hC⟩ := h r
  refine ⟨C,fun j => ?_⟩
  have he : S.resolution.band j * S.U x = S.U x * S.resolution.band j := by
    change S.read (sliceSymbol j) * S.read (translationWave x) =
      S.read (translationWave x) * S.read (sliceSymbol j)
    rw [← S.mul (slice_bounded _) (translationWave_bounded _),
        ← S.mul (translationWave_bounded _) (slice_bounded _)]
    exact congrArg S.read (funext fun _ => mul_comm _ _)
  change (1+(j:ℝ))^r * ‖(S.resolution.band j * S.U x) v‖ ≤ C
  rw [he,ContinuousLinearMap.mul_apply,S.unitary]
  exact hC j

def JointSpectrum.translations (Ω : H) (fixed : ∀ x, S.U x Ω = Ω)
    (unique : ∀ v, ⟪Ω,v⟫_ℂ = 0 → (∀ x, S.U (splitPosition x) v = v) → v = 0) :
    VacuumTranslations H where
  U x := S.U (splitPosition x)
  vac := Ω
  mul x y v := by
    have he : splitPosition (x+y) = splitPosition x + splitPosition y := rfl
    rw [he,S.U_add]
    rfl
  isometry x := S.unitary _
  invariant x v := by
    have h := S.U_adjoint (-splitPosition x) Ω v
    rw [neg_neg,fixed] at h
    exact h.symm
  unique := unique

#print axioms XuGap.splitPosition_continuous
#print axioms XuGap.translationWave_norm
#print axioms XuGap.translationWave_bounded
#print axioms XuGap.translationWave_add
#print axioms XuGap.translationWave_neg
#print axioms XuGap.translationWave_zero
#print axioms XuGap.JointSpectrum.U_zero
#print axioms XuGap.JointSpectrum.U_add
#print axioms XuGap.JointSpectrum.U_adjoint
#print axioms XuGap.JointSpectrum.unitary
#print axioms XuGap.JointSpectrum.U_strong
#print axioms XuGap.JointSpectrum.U_cut
#print axioms XuGap.JointSpectrum.U_smooth

end XuGap

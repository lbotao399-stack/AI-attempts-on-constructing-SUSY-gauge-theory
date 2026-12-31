import XuGap.ActualFiniteBandUltralimitNativeProductBlock

noncomputable section

open scoped InnerProductSpace

namespace XuGap

namespace ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : JointSpectrum H) (e : ℕ → ℝ)

def nativePositiveProduct (m : ℕ) (Q : ℕ → H →L[ℂ] H)
    (C : ℝ) (hC : ∀ i, ‖Q i‖ ≤ C)
    (hQ : ∀ i, Q i * S.cut (e i*m) = Q i) : NativeBoundedMap S e where
  data i := ContinuousLinearMap.adjoint (Q i) * Q i
  cost := C^2
  normBound i := by
    refine (norm_mul_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC i) 2
  band L hL := by
    refine ⟨m,Nat.cast_nonneg m,fun i v hv => ?_⟩
    have hh := congrArg ContinuousLinearMap.adjoint (hQ i)
    change ContinuousLinearMap.adjoint (Q i ∘L S.cut (e i*m)) = _ at hh
    rw [ContinuousLinearMap.adjoint_comp] at hh
    have hs : ContinuousLinearMap.adjoint (S.cut (e i*m))=S.cut (e i*m) := by
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℂ
      intro u
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hs : (fun p => star (energySymbol (e i*m) p)) = energySymbol (e i*m) := by
        funext p; unfold energySymbol; split <;> simp
      change ⟪S.read (energySymbol (e i*m)) u,v⟫_ℂ = _
      rw [S.starLaw (energySymbol_bounded _),hs]
      rfl
    rw [hs] at hh
    change S.cut (e i*m) (ContinuousLinearMap.adjoint (Q i) (Q i v)) = _
    exact DFunLike.congr_fun hh (Q i v)

end ActualUltraPreHilbert

end XuGap

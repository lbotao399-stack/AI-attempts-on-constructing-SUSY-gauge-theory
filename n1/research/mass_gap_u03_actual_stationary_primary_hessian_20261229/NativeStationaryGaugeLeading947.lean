import Mathlib
namespace XuGap.NativeStationaryGaugeLeading947
noncomputable section
open Filter Topology
variable {R:Type*} [NormedRing R]

/-- Quotient the actual leading-order source expansion only after
lower orders vanish. A true near-identity endpoint rotation acts
trivially on the leading coefficient. Both actual endpoints are
included, no independent scalar history. -/
theorem leading_covariance_limit (L H G F:ℝ→R) (X Y:R)
    (hL:Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 1))
    (hG:Tendsto G (𝓝[≠] (0:ℝ)) (𝓝 1))
    (hH:Tendsto H (𝓝[≠] (0:ℝ)) (𝓝 X))
    (hF:Tendsto F (𝓝[≠] (0:ℝ)) (𝓝 Y))
    (hCov:∀ᶠ t in 𝓝[≠] (0:ℝ),F t=L t*H t*G t):Y=X:=by
  have hmul:=hL.mul hH |>.mul hG
  have hlim:Tendsto F (𝓝[≠] (0:ℝ)) (𝓝 X):=by
    apply Tendsto.congr' (hCov.mono (fun t ht => ht.symm))
    simpa using hmul
  exact tendsto_nhds_unique hF hlim

variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Actual leading linear graph coefficient invariant under the
gauge tangent shift: it kills that gradient input. -/
theorem linear_gradient_zero (P:E→ₗ[ℝ]F) (g:E) (h:∀ v:E,P (v+g)=P v):P g=0:=by
  simpa using h 0

/-- Actual degree-2 leading symmetric Taylor coefficient: the
same diagonal gauge identity polarizes to EACH ordered slot.
The repeated same-link input is not erased by an unrelated
square or by choosing a skew polarization. -/
theorem bilinear_gradient_zero (B:E→ₗ[ℝ] E→ₗ[ℝ]F)
    (hSym:∀ u v,B u v=B v u) (g:E)
    (h:∀ v:E,B (v+g) (v+g)=B v v):
    (∀ v:E,B v g=0)∧(∀ v:E,B g v=0):=by
  have hgg:B g g=0:=by simpa using h 0
  have hOne(v:E):B v g=0:=by
    have hh:=h v
    simp only [map_add,LinearMap.add_apply] at hh
    rw [hSym g v,hgg,add_zero] at hh
    have he:(2:ℝ) • B v g=0:=by
      have hx:B v v+(B v g+B v g)=B v v:=by
        calc
          _=(B v v+B v g)+B v g:=by abel
          _=_:=hh
      have hz:B v g+B v g=0:=add_left_cancel (hx.trans (add_zero _).symm)
      simpa [two_smul] using hz
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  exact ⟨hOne,fun v=>by rw [hSym];exact hOne v⟩

end
end XuGap.NativeStationaryGaugeLeading947
#print axioms XuGap.NativeStationaryGaugeLeading947.leading_covariance_limit
#print axioms XuGap.NativeStationaryGaugeLeading947.linear_gradient_zero
#print axioms XuGap.NativeStationaryGaugeLeading947.bilinear_gradient_zero

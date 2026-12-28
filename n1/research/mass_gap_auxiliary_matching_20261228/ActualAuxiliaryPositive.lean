import XuGap.ActualAuxiliaryMatching
namespace XuGap.ActualAuxiliaryMatching
open Filter Topology

/-- Pair(4) to Nonvanishing(7): pass the same bare source/partition
ratio to the cutoff-first selected cofinal limit. The lower bound is
in the original normalization; W is the physical profile product
(d^8 ∫f ∫g), fixed positive. -/
theorem positive_auxiliary_coefficient {ι : Type*} (l : Filter ι) [NeBot l]
    (Z N u : ι→ℝ) (c C d W xiP : ℝ)
    (hc:0<c) (hC:0<C) (hd:0<d) (hW:0<W)
    (hbound:∀ᶠ i in l,c≤Real.exp (-u i)*Z i ∧ Real.exp (-u i)*Z i≤C ∧
      d≤Real.exp (-u i)*N i)
    (hlim:Tendsto (fun i=>N i/Z i) l (𝓝 (xiP*W))) :
    d/(C*W)≤xiP ∧ 0<xiP := by
  have hb : ∀ᶠ i in l,d/C≤N i/Z i := by
    filter_upwards [hbound] with i hi
    exact (pair_ratio_bound (Z i) (N i) (u i) c C d hc hi.1 hi.2.1 hd hi.2.2).2
  have hl : d/C≤xiP*W := ge_of_tendsto hlim hb
  have hl' : d/(C*W)≤xiP := by
    apply (div_le_iff₀ (mul_pos hC hW)).2
    have := (div_le_iff₀ hC).mp hl
    nlinarith [mul_comm C W, mul_comm (xiP*W) C]
  exact ⟨hl', (div_pos hd (mul_pos hC hW)).trans_le hl'⟩

/-- Complete conditional end of Nonvanishing: positive original P
numerator and its actual cutoff limit, common A-centered coefficient
with vanishing q-defect, finite neutral scalar Ring exactness, and P
Ward annihilation give strict positive A coefficient (not merely
nonzero absolute value). -/
theorem positive_common_coefficient {ι V U W : Type*} (l : Filter ι) [NeBot l]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (Z N u : ι→ℝ) (c C d w xiP : ℝ)
    (hc:0<c) (hC:0<C) (hd:0<d) (hw:0<w)
    (hbound:∀ᶠ i in l,c≤Real.exp (-u i)*Z i ∧ Real.exp (-u i)*Z i≤C ∧
      d≤Real.exp (-u i)*N i)
    (hlim:Tendsto (fun i=>N i/Z i) l (𝓝 (xiP*w)))
    (q : V →L[ℂ] U) (primitive : W →L[ℂ] V)
    (m : V →L[ℂ] ℂ) (hWard : ∀ y,m (primitive y)=0)
    (hExact : LinearMap.ker q.toLinearMap ≤ LinearMap.range primitive.toLinearMap)
    (xi:ℂ)
    (h : ∀ ε:ℝ, 0<ε → ∃ x:V, ‖(xiP:ℂ)-xi-m x‖≤ε ∧ ‖q x‖≤ε) :
    xi=(xiP:ℂ) ∧ d/(C*w)≤xi.re ∧ 0<xi.re ∧ xi.im=0 := by
  have he := invariant_common_coefficient_finite q primitive m hWard hExact xi (xiP:ℂ) h
  have hp := positive_auxiliary_coefficient l Z N u c C d w xiP hc hC hd hw hbound hlim
  rw [he]
  simpa using hp

end XuGap.ActualAuxiliaryMatching
#print axioms XuGap.ActualAuxiliaryMatching.positive_auxiliary_coefficient
#print axioms XuGap.ActualAuxiliaryMatching.positive_common_coefficient

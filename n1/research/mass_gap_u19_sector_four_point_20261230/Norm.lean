import SectorFourth.Word

/-! Cauchy–Schwarz for words and their ordered adjoints. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {l : Block T}

theorem inner_move (h : Fields T) (l : Block T) (v w : T.U.smooth) :
    ⟪(w : T.H), (vector T l v : T.H)⟫_ℂ =
      ⟪(vector T (dagger T l) w : T.H), (v : T.H)⟫_ℂ := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih =>
    have hd : dagger T (p :: l) = dagger T l ++ [flip T p] := by
      simp only [dagger, List.map_cons, List.reverse_cons]
    rw [hd, app, cons]
    exact (h.field_star p.1 p.2 (bar p.2) (fun _ => rfl) _ w).trans (ih _)

theorem inner_read (h : Fields T) (l r : Block T) :
    vev T (dagger T l ++ r) =
      ⟪(vector T l T.Ω : T.H), (vector T r T.Ω : T.H)⟫_ℂ := by
  change ⟪(T.Ω : T.H), (vector T _ T.Ω : T.H)⟫_ℂ = _
  rw [app]
  exact congrArg (conj : ℂ → ℂ) (inner_move h l T.Ω (vector T r T.Ω)) |>.symm |>
    fun e => by simpa only [inner_conj_symm] using e

theorem positive (h : Fields T) (l : Block T) :
    (vev T (square T l)).re = ‖(vector T l T.Ω : T.H)‖^2 := by
  rw [square, inner_read h, inner_self_eq_norm_sq_to_K]
  change (((‖(vector T l T.Ω : T.H)‖ : ℝ) : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem vac_bound (h : Fields T) (l : Block T) :
    ‖vev T l‖^2 ≤ (vev T (square T l)).re := by
  rw [positive h]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he := norm_inner_le_norm (𝕜 := ℂ) (T.Ω : T.H) (vector T l T.Ω : T.H)
  rw [h.vacuum_norm,one_mul] at he
  exact he

#print axioms SectorFourth.inner_move
#print axioms SectorFourth.inner_read
#print axioms SectorFourth.positive
#print axioms SectorFourth.vac_bound

end SectorFourth
end

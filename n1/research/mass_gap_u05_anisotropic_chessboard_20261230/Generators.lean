import StripBound.Windows

/-! The full operator estimate for each generating label. The cutoff and state count no longer enter the constants. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
open MassLift
variable {idx : Fin 4 → ℤ}
def Estimate (S : Schwinger) (o : Ops) (V : Label) : Prop :=
  ∃ (N : ℕ) (C : ℝ) (J : Finset (ℕ × ℕ)), 0 ≤ C ∧
    ∀ (ε : ℝ) (f : Test), Near ε f → ε ≤ 1 → ∀ (F K : Packet),
      ‖through S o F K ε (V,f)‖ ≤
        C / ε^N * meter J f * √(square S o F) * √(square S o K)

theorem one_piece (P : Budget D A) (e : Inputs χ z₀ D) (q : Laws σ.S G o)
    (d : Compatible G o D.θ) (y : Admissible D R) (l : 4+2*D.a₀ < R)
    (b : 2+4*D.a₀ ≤ R) (h : Near ε f) (k : ε ≤ 1) (z : V ∈ A)
    (F K : Packet) (M : ℕ) (n : Fin 4 → ℕ) :
    ‖through σ.S o F K ε (V,share P.r V (fragment D e.grid.pos M f n))‖ ≤
      rate P R ε * √(square σ.S o F) * √(square σ.S o K) := by
  let v := gridVec D (offset M n)
  have sub := h.shrink ((normalized_sub P.r (V,cut e.grid.pos v f)).trans
    (cut_sub e.grid.pos v f))
  have a := local_cut e.grid.pos h b z v P.r
  have t := localized P e q d y l h.pos k a (F.across (undo_spatial v))
    (K.across (undo_spatial v))
  rw [through_move q (undo_spatial v) sub,square_move q,square_move q] at t
  exact t

theorem estimate_generator (e : Inputs χ z₀ D) (q : Laws σ.S G o)
    (d : Compatible G o D.θ) (hv : V ∈ D.G) : Estimate σ.S o V := by
  obtain ⟨A,z,a⟩ := e.conventions.orbit _ hv
  obtain ⟨P⟩ := budget e (show Family D A from ⟨a.1,a.2⟩)
  obtain ⟨R,hR,y⟩ := large_width e.grid (max (4+2*D.a₀) (2+4*D.a₀))
  have l := (le_max_left _ _).trans_lt hR
  have b := (le_max_right _ _).trans hR.le
  let C := totalCharge D e.grid.pos P.r
  have c : 0 < C := totalCharge_pos _ _ _
  refine ⟨P.K,C * localConst P R,gauges P.r,
    (mul_pos c (local_pos _ _)).le,?_⟩
  intro ε f h k F K
  obtain ⟨M,m⟩ := partition e.grid.pos f h.compact P.r V
  let g := fragment D e.grid.pos M f
  let Z := rate P R ε * √(square σ.S o F) * √(square σ.S o K)
  have a₁ : 0 ≤ rate P R ε := (div_pos (local_pos _ _) (pow_pos h.pos _)).le
  have z₀ : 0 ≤ Z := by unfold Z; positivity
  have r (n : Fin 4 → ℕ) : Near ε (share P.r V (g n)) :=
    h.shrink ((normalized_sub _ _).trans (cut_sub _ _ _))
  rw [through_sum q.pts m h (fun i _ => r i)]
  refine (norm_sum_le _ _).trans ?_
  have bound : (∑ n ∈ tiles M, gauge P.r (g n) * Z) ≤ C * meter (gauges P.r) f * Z := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (total_cut e.grid.pos _ _ _) z₀
  refine le_trans ?_ (bound.trans_eq ?_)
  · apply Finset.sum_le_sum
    intro n _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (one_piece P e q d y l b h k z F K M n) (apply_nonneg _ _)
  unfold Z rate
  ring

#print axioms StripBound.Estimate
#print axioms StripBound.one_piece
#print axioms StripBound.estimate_generator

end StripBound
end

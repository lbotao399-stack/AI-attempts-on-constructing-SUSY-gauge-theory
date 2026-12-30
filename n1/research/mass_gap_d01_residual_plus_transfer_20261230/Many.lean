import MassLift.Factors
import LatticeDag.Chessboard

/-! ManyFields keeps the same power of the distance and the same cutoff order. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
open LatticeDag.FieldNodes

theorem all_subwords {w : Word} (P : ℕ → Word → Prop)
    (h : ∀ s, s.Sublist w → ∀ᶠ N in atTop, P N s) :
    ∀ᶠ N in atTop, ∀ s, s.Sublist w → P N s := by
  classical
  simp only [← List.mem_sublists, ← List.mem_toFinset] at h ⊢
  exact (eventually_all_finset _).2 h

theorem change_many {z : Scalar} (h : ManyFields D) (hc : VolumeChange D z) :
    ManyFields (reset D z) := by
  intro A hA
  obtain ⟨C,K,r,hC⟩ := h A hA
  obtain ⟨L,t,hL,hv⟩ := hc A hA
  let B := 1 + |C| + A.card * L
  have hA0 : 0 ≤ (A.card : ℝ) * L := by positivity
  have b1 : 1 ≤ B := by unfold B; linarith [abs_nonneg C]
  have b2 : |C| ≤ B := by unfold B; linarith
  have b3 : C + A.card * L ≤ B := by unfold B; linarith [le_abs_self C]
  let u := max r t
  refine ⟨B,K,u,?_⟩
  filter_upwards [hC,hv] with i h vi ε w hε h1 hw hin sep
  let d := tr.side i ^ 4
  have hd : 0 ≤ d := by unfold d; positivity
  have hall : ∀ᶠ N in atTop, ∀ s, s.Sublist w →
      ‖wordVal D.R D.z i N s‖ ≤ Real.exp (C*d) * (s.map (term B ε K u)).prod := by
    apply all_subwords
    intro s hs
    filter_upwards [h ε s hε h1 (fun q hq => hw q (hs.subset hq))
      (fun q hq => hin q (hs.subset hq)) (sep.sublist hs)] with N hN
    exact hN.trans (mul_le_mul_of_nonneg_left (term_prod hε b2 (le_max_left r t) K s)
      (Real.exp_pos _).le)
  filter_upwards [hall,vi ε hε] with N prices hn
  obtain ⟨E,hz,he⟩ := hn
  have ht : ∀ p ∈ w, 0 ≤ term B ε K u p := fun p _ =>
    (apply_nonneg _ _).trans (term_ge b1 hε h1 K u p)
  have pay (p : Mark) (_ : p ∈ w) :
      ‖E p.1 p.2‖ ≤ ‖E p.1 (normalizedTest u p)‖ * term B ε K u p :=
    (normalized_pay E u p).le.trans (mul_le_mul_of_nonneg_left (term_ge b1 hε h1 K u p)
      (norm_nonneg _))
  have bound := volume_word hz he hw hin hε sep (normalizedTest u)
    (fun p _ => normalized_sub _ p) (fun p _ => normalized_unit (le_max_right r t) p)
    _ ht pay (Real.exp_pos _).le prices
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (weights_nonneg _ _ ht))
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_assoc (A.card : ℝ), ← add_mul]
  exact mul_le_mul_of_nonneg_right b3 hd

#print axioms MassLift.all_subwords
#print axioms MassLift.change_many

end MassLift
end

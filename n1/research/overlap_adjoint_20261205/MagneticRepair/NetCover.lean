import NetPick

/-!
# A finite absolute net at the original tolerance, chosen independently of the input
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {d : ℕ} {w : Fin d → ℕ}
open scoped Classical
variable {W : Field w} {r s : ℝ} {F : Frames w} {L : List (Frames w)}
    {z t : Vertex w → ZMod 2}

def representative (q : ℕ) (i : Cells q) :=
  if h : ∃ x, cell q x = i then h.choose else (1 : SU2)

theorem representative_cell (q : ℕ) (u : SU2) : cell q (representative q (cell q u)) = cell q u := by
  have e : ∃ x, cell q x = cell q u := ⟨u,rfl⟩
  rw [representative,dif_pos e]
  exact e.choose_spec

def base (w : Fin d → ℕ) (q : ℕ) : List (Frames w) :=
  (univ : Finset (Vertex w → Cells q)).toList.map fun j x => representative q (j x)

def covers (L : List (Frames w)) (s : ℝ) :=
  ∀ F : Frames w, ∃ G ∈ L, ∀ x, chord (F x) (G x) ≤ s

theorem possible (w : Fin d → ℕ) (q : ℕ) (p : 0 < q) :
    covers (base w q) (4/(q:ℝ)) := by
  intro F
  let j := fun x => cell q (F x)
  refine ⟨fun x => representative q (j x),List.mem_map.mpr ⟨j,?_,rfl⟩,fun x => ?_⟩
  · simp
  have h := cell_bound p (representative_cell q (F x)).symm
  change ‖fundamental (F x) - fundamental (representative q (cell q (F x)))‖ ≤ (4:ℝ)/q
  rw [div_eq_mul_inv]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem covers.ordered_net (p : covers L s) : covers (ordered L) s := by
  intro f
  obtain ⟨g,a,b⟩ := p f
  exact ⟨g,in_ordered a,b⟩

def reference (w : Fin d → ℕ) (C : ℕ) := base w (4*C)

theorem base_covers (w : Fin d → ℕ) {C : ℕ} (p : 0 < C) :
    covers (reference w C) ((C:ℝ)⁻¹) := by
  have r := possible w (4*C) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,show (4:ℝ)/(4*C) = (C:ℝ)⁻¹ by field_simp] at r
  exact r

theorem chord_right_le (u v a : SU2) : chord (u*a) (v*a) ≤ chord u v := by
  rw [chord,chord,fund_mul,fund_mul,←sub_mul]
  exact (norm_mul_le _ _).trans_eq (by rw [fund_norm_one,mul_one])

theorem endpoint_cost (u v x y a : SU2) :
    chord a (v⁻¹*y) ≤ chord a (u⁻¹*x) + chord u v + chord x y := by
  rw [fit_equation,fit_equation]
  have e := chord_triangle (v*a) (u*a) y
  have f := chord_triangle (u*a) x y
  have g := chord_right_le v u a
  rw [chord_symm v u] at g
  change chord (v*a) y ≤ chord (u*a) x + chord u v + chord x y
  linarith only [e,f,g]

theorem hasFit.of_cover (l : covers L s) (p : ∃ F, boundary W r F) :
    hasFit W (r+2*s) L := by
  obtain ⟨F,a⟩ := p
  obtain ⟨G,q,e⟩ := l F
  refine ⟨G,q,?_⟩
  intro i x y f b
  exact (endpoint_cost (F x) (G x) (F y) (G y) (W x y)).trans (by
    have k := a i x y f b
    unfold pureLink at k
    linarith only [e x,e y,k])

theorem actual_hit {C : ℕ} (p : 0 < C) {K : ℝ}
    (b : ∃ F, boundary W (K/C) F) :
    hasFit W ((K+2)/C) (ordered (reference w C)) := by
  rw [add_div,div_eq_mul_inv (2:ℝ)]
  exact hasFit.of_cover (base_covers w p).ordered_net b

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.representative_cell
#print axioms XuGap.MagneticGrid.FixedNet.possible
#print axioms XuGap.MagneticGrid.FixedNet.covers.ordered_net
#print axioms XuGap.MagneticGrid.FixedNet.base_covers
#print axioms XuGap.MagneticGrid.FixedNet.chord_right_le
#print axioms XuGap.MagneticGrid.FixedNet.endpoint_cost
#print axioms XuGap.MagneticGrid.FixedNet.hasFit.of_cover
#print axioms XuGap.MagneticGrid.FixedNet.actual_hit

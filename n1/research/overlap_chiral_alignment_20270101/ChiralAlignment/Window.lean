import ChiralAlignment.Kernel

/-! A common bounded normalization and one scalar test at arbitrarily late levels suffice. The two vectors need not converge, and a single phase need not work at different levels. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {T : Theory} {F : Frame freeM T} {p m : T.dim 6}

def Window (F : Frame freeM T) (p m : T.dim 6) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ᶠ i in atTop, ∃ t : ℂ, ‖t • F.J 6 i p‖ ≤ C ∧ ‖t • F.J 6 i m‖ ≤ C ∧
      ‖detect (t • F.J 6 i p)‖ ≤ ε ∧ c ≤ ‖detect (t • F.J 6 i m)‖

def Visible (F : Frame freeM T) (p m : T.dim 6) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ᶠ i in atTop, ∃ t : ℂ, ‖t • F.J 6 i p‖ ≤ C ∧ ‖t • F.J 6 i m‖ ≤ C ∧
      c ≤ ‖detect (t • F.J 6 i m)‖

theorem scaled {x y : freeM.X 6} {C c : ℝ} (u : 0 < C) (v : 0 < c) (z : ℂ)
    (a : ‖x‖ ≤ C) (b : ‖y‖ ≤ C)
    (r : ‖detect x‖ ≤ c / (4 * (1 + ‖z‖))) (w : c ≤ ‖detect y‖) :
    (c / (2 * (C + ‖z‖ * C))) * ‖y - z • x‖ < ‖detect (y - z • x)‖ := by
  have j : ‖y - z • x‖ ≤ C + ‖z‖ * C := by
    refine (norm_sub_le ..).trans (add_le_add b ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  have t : (c / (2 * (C + ‖z‖ * C))) * ‖y - z • x‖ ≤ c / 2 := by
    refine (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ c / (2 * (C + ‖z‖ * C)))).trans ?_
    rw [← div_div,div_mul_cancel₀ _ (by positivity)]
  rw [map_sub,map_smul]
  have d := norm_sub_norm_le (detect y) (z • detect x)
  rw [norm_smul] at d
  have k := (le_div_iff₀ (by positivity : 0 < 4 * (1 + ‖z‖))).mp r
  nlinarith [norm_nonneg (detect x)]

theorem of_window (h : Window F p m) : Axis F p m := by
  obtain ⟨C,c,u,v,h⟩ := h
  intro z
  refine ⟨c / (2 * (C + ‖z‖ * C)),by positivity,?_⟩
  apply (h (c / (4 * (1 + ‖z‖))) (by positivity)).mono
  rintro i ⟨t,a,b,r,w⟩
  have j := scaled u v z a b r w
  rw [smul_comm z t,← smul_sub,← map_smul (F.J 6 i) z,← map_sub,map_smul detect,
    norm_smul,norm_smul,← mul_assoc,mul_comm _ ‖t‖,mul_assoc] at j
  exact lt_of_mul_lt_mul_left j (norm_nonneg _)

theorem of_closed (f : F.Free3) (v : Visible F p m) (z : T.δb 1 p = 0) : Window F p m := by
  obtain ⟨C,c,u,w,v⟩ := v
  refine ⟨C,c,u,w,fun ε e => ?_⟩
  apply (v.and_eventually (bounded f 1 pick C e)).mono
  rintro i ⟨⟨t,a,b,h⟩,l⟩
  refine ⟨t,a,b,?_,h⟩
  have s := l (t • p) (by rw [Submodule.coe_smul,map_smul,z,smul_zero]) (by rwa [map_smul])
  rw [map_smul (F.J 6 i)] at s
  exact s.le

end ChiralAlignment

#print axioms ChiralAlignment.scaled
#print axioms ChiralAlignment.of_window
#print axioms ChiralAlignment.of_closed

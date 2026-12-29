import NetCenter

/-!
# Rectangular cells, boundary edges and the actual low-dimensional retention rule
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

variable {d : ℕ}

abbrev Vertex (w : Fin d → ℕ) := (i : Fin d) → Fin (w i+1)
abbrev Field (w : Fin d → ℕ) := Vertex w → Vertex w → SU2
abbrev Frames (w : Fin d → ℕ) := Vertex w → SU2
variable {w : Fin d → ℕ}

def forward (i : Fin d) (x y : Vertex w) :=
  (x i).val+1 = (y i).val ∧ ∀ j, j ≠ i → x j = y j

def wall (i : Fin d) (x : Vertex w) :=
  ∃ j, j ≠ i ∧ ((x j).val = 0 ∨ (x j).val = w j)

def axis (w : Fin d → ℕ) (i : Fin d) (t : ℕ) : Vertex w := fun j =>
  if j=i then ⟨min t (w j),Nat.lt_succ_of_le (min_le_right _ _)⟩ else 0

theorem axis_at (i : Fin d) (x : Vertex w) :
    axis w i (x i).val i = x i := by
  apply Fin.ext
  simp [axis,min_eq_left (Nat.le_of_lt_succ (x i).isLt)]

theorem along_axis (i : Fin d) {x y : Vertex w} (p : forward i x y) :
    forward i (axis w i (x i).val) (axis w i (y i).val) := by
  refine ⟨by rw [axis_at,axis_at]; exact p.1,?_⟩
  intro j a
  simp [axis,a]

theorem axis_wall (h : 2 ≤ d) (i : Fin d) (t : ℕ) : wall i (axis w i t) := by
  obtain ⟨j,a⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases g : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro k; have := congrArg Fin.val k; simp [g] at this⟩
    exact ⟨⟨0,by omega⟩,fun k => g (congrArg Fin.val k.symm)⟩
  exact ⟨j,a,Or.inl (by simp [axis,a])⟩

def pureLink (F : Frames w) : Field w := fun x y => (F x)⁻¹ * F y

def fits (W : Field w) (r : ℝ) (F : Frames w) :=
  ∀ i x y, forward i x y → chord (W x y) (pureLink F x y) ≤ r

def boundary (W : Field w) (r : ℝ) (F : Frames w) :=
  ∀ i x y, forward i x y → wall i x → chord (W x y) (pureLink F x y) ≤ r

theorem fit_equation (U x y : SU2) :
    chord U (x⁻¹*y) = ‖fundamental (x*U)-fundamental y‖ := by
  unfold chord
  rw [←chord_left x, mul_inv_cancel_left]

theorem interval_fit (h : d < 2) (W : Field w) {r : ℝ} (hr : 0 ≤ r) :
    ∃ F, fits W r F := by
  by_cases l : d=0
  · subst d
    exact ⟨fun _ => 1,fun i => Fin.elim0 i⟩
  let i : Fin d := ⟨0,by omega⟩
  have same (j : Fin d) : j=i := Fin.ext (by dsimp [i]; omega)
  have eqn (x : Vertex w) : axis w i (x i).val = x := by
    funext j
    rw [same j,axis_at]
  let b := fun t => W (axis w i t) (axis w i (t+1))
  let F : Frames w := fun x => ((List.range (x i).val).map b).prod
  refine ⟨F,?_⟩
  intro j x y p
  rw [same j] at p
  have e : F y = F x * W x y := by
    have a : b (x i).val = W x y := by
      dsimp [b]
      rw [p.1,eqn,eqn]
    dsimp only [F]
    rw [←p.1,List.range_succ,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,a]
  rw [pureLink,e,inv_mul_cancel_left,chord,sub_self,norm_zero]
  exact hr

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.axis_at
#print axioms XuGap.MagneticGrid.FixedNet.along_axis
#print axioms XuGap.MagneticGrid.FixedNet.axis_wall
#print axioms XuGap.MagneticGrid.FixedNet.fit_equation
#print axioms XuGap.MagneticGrid.FixedNet.interval_fit

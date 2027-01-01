import ChargeLimit.TreeCompleteness
import ChargeLimit.TreeAlgebra

/-! All three colors at once. The ordered product of three actual turns realizes every velocity. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

theorem coordinates_iff : SmoothAt f ↔ ∃! v, Path f v := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := exists_matrix h
    have hd : Path f (coordinates X) := by
      unfold Path
      rw [reconstruct hX.unitary hX.traceless]
      exact hX
    exact ⟨_,hd,fun _ h => unique h hd⟩
  rintro ⟨v,h,_⟩
  exact ⟨h.initial,fun i j => (h.entries i j).differentiableAt⟩

def axis (a : Fin 3) (s t : ℝ) : SU2 := Adapter.old a (s*t)

theorem single (a : Fin 3) (s : ℝ) :
    Starts (axis a s) ((-Complex.I/2 * (s:ℂ)) • pauli a) := by
  refine ⟨by simp [axis,Adapter.old,arc_zero],fun i j => ?_⟩
  have ht : HasDerivAt (fun t => (Adapter.old a t).val i j) ((-Complex.I/2) * pauli a i j)
      (s*0) := by rw [mul_zero]; exact Adapter.tangent _ _ _
  have hh := ht.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul s)
  simp only [Function.comp_def,mul_one,Complex.real_smul] at hh
  apply hh.congr_deriv
  rw [Matrix.smul_apply,smul_eq_mul]
  ring

def chart (v : Vec) (t : ℝ) : SU2 := axis 0 (v 0) t * axis 1 (v 1) t * axis 2 (v 2) t

theorem realize (v : Vec) : Path (chart v) v := by
  unfold Path gen
  rw [Fin.sum_univ_three]
  exact ((single 0 (v 0)).product (single 1 (v 1))).product (single 2 (v 2))

end ChargeLimit.Tree

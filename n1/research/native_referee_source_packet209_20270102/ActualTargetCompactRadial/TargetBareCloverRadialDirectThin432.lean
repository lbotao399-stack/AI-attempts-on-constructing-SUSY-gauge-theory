import TargetBareCloverLiteralRadialCoreUltra432

/-! Direct constant-curvature radial test at the literal fine root 1. Neither
the finite AP zero mode nor an interacting normalized law is identified here. -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def radialPhase (u : ℝ) : SU2 :=
  ⟨!![Complex.exp ((u:ℂ)*I),0;0,Complex.exp (-(u:ℂ)*I)], by
    rw [mem_specialUnitaryGroup_iff]
    have h : Complex.exp ((u:ℂ)*I) * Complex.exp (-(u:ℂ)*I) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2 <;> ring
    have hp : conj (Complex.exp ((u:ℂ)*I)) = Complex.exp (-(u:ℂ)*I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    have hn : conj (Complex.exp (-(u:ℂ)*I)) = Complex.exp ((u:ℂ)*I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    have hr : Complex.exp (-(u:ℂ)*I) * Complex.exp ((u:ℂ)*I) = 1 := by
      rw [mul_comm]; exact h
    simp only [neg_mul] at h hp hn hr
    constructor
    · rw [mem_unitaryGroup_iff]
      ext i j
      simp only [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [hp,hn,h,hr,neg_mul]
    · simpa [det_fin_two] using h⟩

theorem radialPhase_zero : radialPhase 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [radialPhase]

theorem radialPhase_add (u v : ℝ) :
    radialPhase u * radialPhase v = radialPhase (u+v) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radialPhase,Matrix.mul_apply,Fin.sum_univ_two,← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

theorem radialPhase_neg (u : ℝ) : (radialPhase u)⁻¹ = radialPhase (-u) := by
  apply inv_eq_of_mul_eq_one_right
  rw [radialPhase_add,add_neg_cancel,radialPhase_zero]

def radialSign (s : Bool) : ℝ := if s then 1 else -1

def radialPlane (i j k l : Fin 4) : ℝ :=
  (if k=i ∧ l=j then 1 else 0) - (if k=j ∧ l=i then 1 else 0)

def radialPotential (i j : Fin 4) (y : Point) (k : Fin 4) : ℝ :=
  (((y i : ℝ)-1) * (if k=j then 1 else 0) -
    ((y j : ℝ)-1) * (if k=i then 1 else 0))/2

def radialLinks (i j : Fin 4) (u : ℝ) : Links :=
  fun e => radialPhase (u * radialPotential i j e.1 e.2)

theorem radialPotential_shift (i j k l : Fin 4) (y : Point) (s : Bool) :
    radialPotential i j (y + displacement k s) l =
    radialPotential i j y l + radialSign s * radialPlane i j k l / 2 := by
  classical
  have hD (r : Fin 4) : (displacement k s r : ℝ) =
      if k=r then radialSign s else 0 := by
    cases s <;> by_cases e : k=r
    all_goals simp [displacement,radialSign,Pi.single_apply,e,eq_comm]
  simp only [radialPotential,Pi.add_apply,Int.cast_add,hD,radialPlane]
  have hI : (if k=i then radialSign s else 0)*(if l=j then (1:ℝ) else 0) =
      radialSign s*(if k=i∧l=j then 1 else 0) := by
    by_cases a:k=i <;> by_cases b:l=j <;> simp [a,b]
  have hJ : (if k=j then radialSign s else 0)*(if l=i then (1:ℝ) else 0) =
      radialSign s*(if k=j∧l=i then 1 else 0) := by
    by_cases a:k=j <;> by_cases b:l=i <;> simp [a,b]
  linear_combination (hI-hJ)/2

theorem radialPotential_root (i j k : Fin 4) :
    radialPotential i j 1 k = 0 := by
  simp [radialPotential]

theorem radialPlane_anti (i j k l : Fin 4) :
    radialPlane i j l k = -radialPlane i j k l := by
  simp only [radialPlane]
  simp only [show (l=i ∧ k=j) ↔ (k=j ∧ l=i) from and_comm,
    show (l=j ∧ k=i) ↔ (k=i ∧ l=j) from and_comm]
  ring

theorem radialEdge (i j : Fin 4) (u : ℝ) (y : Point) (k : Fin 4) (s : Bool) :
    edge (radialLinks i j u) y k s =
      radialPhase (radialSign s * u * radialPotential i j y k) := by
  cases s
  · have h := radialPotential_shift i j k k y false
    have h0 : radialPlane i j k k=0 := by simp [radialPlane,and_comm]
    simp [displacement,h0,sub_eq_add_neg] at h
    simp only [edge,Bool.false_eq_true,if_false,radialLinks,radialPhase_neg,radialSign]
    rw [show radialPotential i j (y-Pi.single k 1) k=radialPotential i j y k by
      simpa [sub_eq_add_neg] using h]
    congr 1 <;> ring
  · simp [edge,radialLinks,radialSign]

theorem radialPath (i j k l : Fin 4) (u : ℝ) (s t : Bool) :
    path (radialLinks i j u) k l s t =
      radialPhase (radialSign s * radialSign t * u * radialPlane i j k l/2) := by
  rw [path,radialEdge,radialEdge,radialPotential_shift,radialPotential_root,
    radialPotential_root,radialPhase_add]
  congr 1 <;> ring

theorem radialFace (i j k l : Fin 4) (u : ℝ) (s t : Bool) :
    face (radialLinks i j u) k l s t =
      radialPhase (radialSign s * radialSign t * u * radialPlane i j k l) := by
  rw [face,radialPath,radialPath,radialPhase_neg,radialPhase_add,radialPlane_anti]
  congr 1 <;> ring

theorem radialSignal (u : ℝ) : signal 2 (radialPhase u) = (Real.sin u : ℂ) := by
  rw [signal]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,radialPhase]
  rw [div_eq_iff (by simp : (2:ℂ)*I ≠ 0)]
  rw [Complex.ofReal_sin]
  simp [pauli,Complex.exp_mul_I]
  rw [show -((u:ℂ)*I)=(-(u:ℂ))*I by ring,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg]
  ring

theorem radialClover (i j k l : Fin 4) (u : ℝ) :
    clover (radialLinks i j u) k l 2 = (Real.sin (u*radialPlane i j k l) : ℂ) := by
  simp [clover,radialFace,radialSignal,radialSign,Real.sin_neg] <;> ring

theorem radialProbe (i j k l : Fin 4) :
    HasDerivAt (fun u : ℝ => (clover (radialLinks i j u) k l 2).re)
      (radialPlane i j k l) 0 := by
  simp only [radialClover,Complex.ofReal_re]
  have h : HasDerivAt (fun v:ℝ=>v*radialPlane i j k l) (radialPlane i j k l) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (radialPlane i j k l)
  simpa using h.sin

theorem radialPlane_oriented {i j k l : Fin 4} (ij : i<j) (kl : k<l) :
    radialPlane i j k l = if k=i ∧ l=j then 1 else 0 := by
  have hn : ¬(k=j ∧ l=i) := by
    rintro ⟨rfl,rfl⟩
    exact (not_lt_of_ge ij.le) kl
  simp [radialPlane,hn]


end
end TargetBareClover
#print axioms TargetBareClover.radialFace
#print axioms TargetBareClover.radialProbe


import TargetBareCloverRadialDirectThin432

/-! The constant radial test is installed on the actual finite doubled gauge
chart, not a global constant AP fermion mode. Outside the finite read window
the links are simply identity; no uniform-curvature torus assertion. -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open scoped Classical
noncomputable section
variable {n : ℕ+}

def radialFine (x : Lattice n) (i j : Fin 4) (u : ℝ) : GaugeField (n*2) :=
  fun e => if h : ∃ y : Point, window y ∧ seenPoint x y = e.1 then
    radialLinks i j u (Classical.choose h,e.2)
  else 1

theorem radialFine_on (hn : 2 ≤ n.val) (x : Lattice n) (i j : Fin 4)
    (u : ℝ) {y : Point} (h : window y) (k : Fin 4) :
    seenLinks x (radialFine x i j u) (y,k) = radialLinks i j u (y,k) := by
  change radialFine x i j u (seenPoint x y,k) = _
  unfold radialFine
  split
  · rename_i hh
    have eq := (window_injective hn x (Classical.choose_spec hh).1 h).mp
      (Classical.choose_spec hh).2
    rw [eq]
  · rename_i hh
    exact (hh ⟨y,h,rfl⟩).elim

theorem radialFinePath (hn : 2 ≤ n.val) (x : Lattice n) (i j k l : Fin 4)
    (u : ℝ) (s t : Bool) :
    path (seenLinks x (radialFine x i j u)) k l s t =
      path (radialLinks i j u) k l s t := by
  have h : window 1 := by intro r; simp
  have d : window (1 - Pi.single k 1) := by
    change window (1 + displacement k false)
    exact window_at k false
  have a : edge (seenLinks x (radialFine x i j u)) 1 k s =
      edge (radialLinks i j u) 1 k s := by
    cases s
    · exact congrArg Inv.inv (radialFine_on hn x i j u d k)
    · exact radialFine_on hn x i j u h k
  rw [path,path,a]
  congr 1
  cases t
  · exact congrArg Inv.inv (radialFine_on hn x i j u (window_back k l s) l)
  · exact radialFine_on hn x i j u (window_at k s) l

theorem radialFineLoop (hn : 2 ≤ n.val) (x : Lattice n) (i j k l : Fin 4)
    (u : ℝ) (s t : Bool) :
    face (seenLinks x (radialFine x i j u)) k l s t =
      radialPhase (radialSign s * radialSign t * u * radialPlane i j k l) := by
  rw [face,radialFinePath hn,radialFinePath hn,← face,radialFace]

theorem radialFineClover (hn : 2 ≤ n.val) (x : Lattice n) (i j k l : Fin 4)
    (u : ℝ) :
    clover (seenLinks x (radialFine x i j u)) k l 2 =
      (Real.sin (u*radialPlane i j k l) : ℂ) := by
  simp [clover,radialFineLoop hn,radialSignal,radialSign,Real.sin_neg] <;> ring

theorem radialFineForward (hn : 2 ≤ n.val) (x : Lattice n) (i j k l : Fin 4)
    (u : ℝ) :
    fieldStrength (radialFine x i j u) x k l 2 =
      (Real.sin (u*radialPlane i j k l) : ℂ) := by
  rw [← literal_colour,radialFineLoop hn,radialSignal]
  simp [radialSign]

theorem radialFineProbe (hn : 2 ≤ n.val) (x : Lattice n) {i j k l : Fin 4}
    (ij : i<j) (kl : k<l) :
    HasDerivAt (fun u : ℝ => (fieldStrength (radialFine x i j u) x k l 2).re)
      (if k=i ∧ l=j then 1 else 0) 0 := by
  simp only [radialFineForward hn,Complex.ofReal_re]
  rw [← radialPlane_oriented ij kl]
  have h : HasDerivAt (fun v:ℝ=>v*radialPlane i j k l) (radialPlane i j k l) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (radialPlane i j k l)
  simpa using h.sin

/-- Original T_c=-i σ_c/2 and hard2+L fine/macro spacing 1/(2L).
For the literal third Pauli direction the scalar angle is therefore
exactly -t/(8L²). This is a local affine test only: actual stationary
reentry and generated interaction errors are separate. -/
def rawFirstRadialAngle (L : ℕ) (t : ℝ) : ℝ := -(t/(8*(L:ℝ)^2))

theorem radialFineFirstScale (hn : 2 ≤ n.val) (x : Lattice n) {i j k l : Fin 4}
    (ij : i<j) (kl : k<l) (L : ℕ) (hL : 0<L) :
    HasDerivAt (fun t : ℝ =>
      (fieldStrength (radialFine x i j (rawFirstRadialAngle L t)) x k l 2).re)
      (-(1/(8*(L:ℝ)^2))*(if k=i ∧ l=j then 1 else 0)) 0 := by
  have h : HasDerivAt (rawFirstRadialAngle L) (-(1/(8*(L:ℝ)^2))) 0 := by
    have he:rawFirstRadialAngle L=(fun t:ℝ=> (-(1/(8*(L:ℝ)^2)))*t) := by
      funext t
      unfold rawFirstRadialAngle
      ring
    rw [he]
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-(1/(8*(L:ℝ)^2)))
  simp only [radialFineForward hn,Complex.ofReal_re]
  have hh := (h.mul_const (radialPlane i j k l)).sin
  simpa [rawFirstRadialAngle,radialPlane_oriented ij kl,mul_comm] using hh

end
end TargetBareClover

#print axioms TargetBareClover.radialFineClover
#print axioms TargetBareClover.radialFineForward
#print axioms TargetBareClover.radialFineProbe

#print axioms TargetBareClover.radialFineFirstScale

import AuxBoundary.FineReflection
import AuxBoundary.FineWilsonFactor

/-! Copy of `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineReflectionWeight.lean` by Renko6626 (commit `fd26954ee`);
only the module names and the namespace (`Step18Aux.Boundary` there) are changed. -/

/-! Reflected elementary fine plaquette factors are identical, not merely
an assumed positive-type cutoff. The actual reflected normal link is
inverted: a reflected normal plaquette is a conjugate inverse of the
literal fine plaquette at the reflected root. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace AuxBoundary
open Paper
open scoped BigOperators

theorem reflectGauge_tangent {N : ℕ+} (axis i : Fin 4) (x : FineSite N)
    (U : GaugeField (N*2)) (hi : i≠axis) :
    reflectGauge (N:=N) axis U (x,i)=U (reflectSite axis x,i) := by
  simp [reflectGauge,reflectLink,hi]

theorem reflectGauge_normal {N : ℕ+} (axis : Fin 4) (x : FineSite N)
    (U : GaugeField (N*2)) :
    reflectGauge (N:=N) axis U (x,axis)=(U (reflectSite axis x-unitStep axis,axis))⁻¹ := by
  simp [reflectGauge,reflectLink]

theorem plaquette_reflect_tangent {N : ℕ+} (axis i j : Fin 4) (x : FineSite N)
    (U : GaugeField (N*2)) (hi : i≠axis) (hj : j≠axis) :
    plaquette (reflectGauge (N:=N) axis U) x i j=plaquette U (reflectSite axis x) i j := by
  unfold plaquette
  rw [reflectGauge_tangent (N:=N) axis i x U hi,
    reflectGauge_tangent (N:=N) axis j (x+unitStep i) U hj,
    reflectGauge_tangent (N:=N) axis j x U hj,
    reflectGauge_tangent (N:=N) axis i (x+unitStep j) U hi,
    reflectSite_shift_tan (N:=N) axis i x hi,reflectSite_shift_tan (N:=N) axis j x hj]

theorem plaquette_reflect_normal_left {N : ℕ+} (axis j : Fin 4) (x : FineSite N)
    (U : GaugeField (N*2)) (hj : j≠axis) :
    let y := reflectSite axis x-unitStep (N:=N*2) axis
    plaquette (reflectGauge (N:=N) axis U) x axis j=
      (U (y,axis))⁻¹*(plaquette U y axis j)⁻¹*U (y,axis) := by
  dsimp only
  let y := reflectSite axis x-unitStep (N:=N*2) axis
  have hy : reflectSite axis x=y+unitStep (N:=N*2) axis := by dsimp [y]; abel
  have hyj : reflectSite axis (x+unitStep (N:=N*2) j)-unitStep (N:=N*2) axis=y+unitStep (N:=N*2) j := by
    rw [reflectSite_shift_tan (N:=N) axis j x hj]
    dsimp [y]
    abel
  unfold plaquette
  rw [reflectGauge_normal (N:=N) axis x U,
    reflectGauge_tangent (N:=N) axis j (x+unitStep axis) U hj,
    reflectGauge_tangent (N:=N) axis j x U hj,
    reflectGauge_normal (N:=N) axis (x+unitStep j) U,
    reflectSite_shift_normal (N:=N) axis x,hyj]
  change (U (y,axis))⁻¹*U (y,j)*(U (reflectSite axis x,j)*(U (y+unitStep j,axis))⁻¹)⁻¹ =
    (U (y,axis))⁻¹*(U (y,axis)*U (y+unitStep axis,j)*(U (y,j)*U (y+unitStep j,axis))⁻¹)⁻¹*U (y,axis)
  rw [hy]
  group

theorem plaquette_reflect_normal_right {N : ℕ+} (axis i : Fin 4) (x : FineSite N)
    (U : GaugeField (N*2)) (hi : i≠axis) :
    let y := reflectSite axis x-unitStep (N:=N*2) axis
    plaquette (reflectGauge (N:=N) axis U) x i axis=
      (U (y,axis))⁻¹*(plaquette U y i axis)⁻¹*U (y,axis) := by
  dsimp only
  let y := reflectSite axis x-unitStep (N:=N*2) axis
  have hy : reflectSite axis x=y+unitStep (N:=N*2) axis := by dsimp [y]; abel
  have hyi : reflectSite axis (x+unitStep (N:=N*2) i)-unitStep (N:=N*2) axis=y+unitStep (N:=N*2) i := by
    rw [reflectSite_shift_tan (N:=N) axis i x hi]
    dsimp [y]
    abel
  unfold plaquette
  rw [reflectGauge_tangent (N:=N) axis i x U hi,
    reflectGauge_normal (N:=N) axis (x+unitStep i) U,
    reflectGauge_normal (N:=N) axis x U,
    reflectGauge_tangent (N:=N) axis i (x+unitStep axis) U hi,
    reflectSite_shift_normal (N:=N) axis x,hyi]
  change U (reflectSite axis x,i)*(U (y+unitStep i,axis))⁻¹*((U (y,axis))⁻¹*U (y,i))⁻¹ =
    (U (y,axis))⁻¹*(U (y,i)*U (y+unitStep i,axis)*(U (y,axis)*U (y+unitStep axis,i))⁻¹)⁻¹*U (y,axis)
  rw [hy]
  group

theorem gaugeFactor_reflect {N : ℕ+} (axis : Fin 4) (β : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) (U : GaugeField (N*2)) (p : FinePlaquette N)
    (hp : p.2.1≠p.2.2) :
    gaugeFactor β c (plaquette (reflectGauge (N:=N) axis U) p.1 p.2.1 p.2.2)=
    gaugeFactor β c (plaquette U (reflectFace axis p).1 p.2.1 p.2.2) := by
  rcases p with ⟨x,i,j⟩
  dsimp at hp
  by_cases hi : i=axis
  · subst i
    have hj : j≠axis := Ne.symm hp
    rw [show (reflectFace axis (N:=N) (x,axis,j)).1=reflectSite axis x-unitStep axis by simp [reflectFace]]
    rw [plaquette_reflect_normal_left (N:=N) axis j x U hj]
    let y := reflectSite axis x-unitStep (N:=N*2) axis
    have he := gaugeFactor_conj β hc (plaquette U y axis j)⁻¹ (U (y,axis))⁻¹
    have h := he.trans (gaugeFactor_inv β hc (plaquette U y axis j))
    simpa only [inv_inv] using h
  · by_cases hj : j=axis
    · subst j
      rw [show (reflectFace axis (N:=N) (x,i,axis)).1=reflectSite axis x-unitStep axis by simp [reflectFace]]
      rw [plaquette_reflect_normal_right (N:=N) axis i x U hi]
      let y := reflectSite axis x-unitStep (N:=N*2) axis
      have he := gaugeFactor_conj β hc (plaquette U y i axis)⁻¹ (U (y,axis))⁻¹
      have h := he.trans (gaugeFactor_inv β hc (plaquette U y i axis))
      simpa only [inv_inv] using h
    · rw [show (reflectFace axis (N:=N) (x,i,j)).1=reflectSite axis x by simp [reflectFace,hi,hj]]
      rw [plaquette_reflect_tangent (N:=N) axis i j x U hi hj]

theorem faceWeight_reflect {N : ℕ+} (axis : Fin 4) (β : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) (U : GaugeField (N*2)) (p : FinePlaquette N) :
    faceWeight β c (reflectGauge (N:=N) axis U) p=faceWeight β c U (reflectFace axis p) := by
  simp only [faceWeight,reflectFace_dirs]
  by_cases h : p.2.1<p.2.2
  · simp only [h,if_true]
    exact gaugeFactor_reflect axis β hc U p (ne_of_lt h)
  · simp [h]

def faceEquiv (N : ℕ+) (axis : Fin 4) : FinePlaquette N≃FinePlaquette N where
  toFun := reflectFace axis
  invFun := reflectFace axis
  left_inv := reflectFace_twice axis
  right_inv := reflectFace_twice axis

/-- Reflected positive slab weight equals negative slab weight. Inversion and
conjugation preserve exactly the real-trace cutoff. -/
theorem slabWeight_reflect {N : ℕ+} (axis : Fin 4) (s : Slab) (β : ℝ) {c : SU2→ℝ}
    (hc : IsCutoff c) (U : GaugeField (N*2)) :
    slabWeight axis s β c (reflectGauge (N:=N) axis U)=slabWeight axis (swapSlab s) β c U := by
  unfold slabWeight
  calc
    _=∏ p : FinePlaquette N,if faceTag axis (reflectFace axis p)=swapSlab s
      then faceWeight β c U (reflectFace axis p) else 1 := by
      apply Finset.prod_congr rfl
      intro p _
      rw [reflectFace_tag,faceWeight_reflect axis β hc U p]
      have h : swapSlab (faceTag axis p)=swapSlab s ↔ faceTag axis p=s := by
        constructor
        · intro h; have he := congrArg swapSlab h; simpa only [swapSlab_twice] using he
        · intro h; rw [h]
      by_cases hp:faceTag axis p=s
      · rw [if_pos hp,if_pos (h.mpr hp)]
      · rw [if_neg hp,if_neg (fun h'=>hp (h.mp h'))]
    _=_ := (faceEquiv N axis).prod_comp (fun p : FinePlaquette N =>
      if faceTag axis p=swapSlab s then faceWeight β c U p else 1)

#print axioms plaquette_reflect_tangent
#print axioms plaquette_reflect_normal_left
#print axioms plaquette_reflect_normal_right
#print axioms gaugeFactor_reflect
#print axioms faceWeight_reflect
#print axioms slabWeight_reflect
end AuxBoundary

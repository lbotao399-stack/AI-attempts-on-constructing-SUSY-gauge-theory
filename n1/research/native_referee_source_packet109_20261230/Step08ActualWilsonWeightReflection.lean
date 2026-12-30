import Paper.Wilson
import Step08ActualDoubledHaarReflection
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem doubled_reflect_plaquette_tangent (cut : Lattice N) (μ i j : Fin 4)
    (hi : i≠μ) (hj : j≠μ) (U : GaugeField (N*2)) (x : Lattice (N*2)) :
    plaquette (doubledReflectGauge cut μ U) x i j=
      plaquette U (doubledReflectSite cut μ x) i j := by
  have h1 := doubledReflectSite_step cut μ i x
  have h2 := doubledReflectSite_step cut μ j x
  rw [if_neg hi] at h1
  rw [if_neg hj] at h2
  simp [plaquette,doubledReflectGauge,hi,hj,h1,h2]

/-- Reflection of the first oriented side of an actual positive plaquette
reverses holonomy up to the precise conjugation based at the reflected head. -/
theorem doubled_reflect_plaquette_first (cut : Lattice N) (i j : Fin 4)
    (h : i≠j) (U : GaugeField (N*2)) (x : Lattice (N*2)) :
    let y := doubledReflectSite cut i (x+unitStep i)
    plaquette (doubledReflectGauge cut i U) x i j=
      (U (y,i))⁻¹*(plaquette U y i j)⁻¹*U (y,i) := by
  dsimp only
  let y := doubledReflectSite cut i (x+unitStep i)
  have hx : doubledReflectSite cut i x=y+unitStep i := by
    have hs := doubledReflectSite_step cut i i x
    rw [if_pos rfl] at hs
    change y=doubledReflectSite cut i x-unitStep i at hs
    rw [hs,sub_add_cancel]
  have hj : doubledReflectSite cut i (x+unitStep j)=y+unitStep i+unitStep j := by
    rw [doubledReflectSite_step,if_neg (Ne.symm h),hx]
  have hij : doubledReflectSite cut i (x+unitStep j+unitStep i)=y+unitStep j := by
    rw [add_right_comm x (unitStep j) (unitStep i),doubledReflectSite_step,if_neg (Ne.symm h)]
  change plaquette (doubledReflectGauge cut i U) x i j =
      (U (y,i))⁻¹*(plaquette U y i j)⁻¹*U (y,i)
  simp only [plaquette,doubledReflectGauge,if_neg (Ne.symm h),hx,hij]
  change (U (y,i))⁻¹*U (y,j)*(U (y+unitStep i,j)*(U (y+unitStep j,i))⁻¹)⁻¹ =
    (U (y,i))⁻¹*(U (y,i)*U (y+unitStep i,j)*(U (y,j)*U (y+unitStep j,i))⁻¹)⁻¹*U (y,i)
  group

theorem doubled_reflect_plaquette_second (cut : Lattice N) (i j : Fin 4)
    (h : i≠j) (U : GaugeField (N*2)) (x : Lattice (N*2)) :
    let y := doubledReflectSite cut j (x+unitStep j)
    plaquette (doubledReflectGauge cut j U) x i j=
      (U (y,j))⁻¹*(plaquette U y i j)⁻¹*U (y,j) := by
  dsimp only
  let y := doubledReflectSite cut j (x+unitStep j)
  have hx : doubledReflectSite cut j x=y+unitStep j := by
    have hs := doubledReflectSite_step cut j j x
    rw [if_pos rfl] at hs
    change y=doubledReflectSite cut j x-unitStep j at hs
    rw [hs,sub_add_cancel]
  have hij : doubledReflectSite cut j (x+unitStep i+unitStep j)=y+unitStep i := by
    rw [add_right_comm x (unitStep i) (unitStep j),doubledReflectSite_step,if_neg h]
  change plaquette (doubledReflectGauge cut j U) x i j =
      (U (y,j))⁻¹*(plaquette U y i j)⁻¹*U (y,j)
  simp only [plaquette,doubledReflectGauge,if_neg h,hx,hij]
  change U (y+unitStep j,i)*(U (y+unitStep i,j))⁻¹*((U (y,j))⁻¹*U (y,i))⁻¹ =
    (U (y,j))⁻¹*(U (y,i)*U (y+unitStep i,j)*(U (y,j)*U (y+unitStep j,i))⁻¹)⁻¹*U (y,j)
  group

def reflectedFace (cut : Lattice N) (μ : Fin 4) (e : Lattice (N*2) × Fin 4 × Fin 4) :
    Lattice (N*2) × Fin 4 × Fin 4 :=
  (if e.2.1=μ ∨ e.2.2=μ then doubledReflectSite cut μ (e.1+unitStep μ)
    else doubledReflectSite cut μ e.1,e.2)

theorem reflectedFace_involutive (cut : Lattice N) (μ : Fin 4) :
    Function.Involutive (reflectedFace cut μ) := by
  rintro ⟨x,i,j⟩
  by_cases h : i=μ ∨ j=μ
  · have hz := doubledReflectSite_step cut μ μ x
    rw [if_pos rfl] at hz
    have hh : doubledReflectSite cut μ (doubledReflectSite cut μ (x+unitStep μ)+unitStep μ)=x := by
      rw [hz,sub_add_cancel,doubledReflectSite_involutive cut μ x]
    simp [reflectedFace,h,hh]
  · simp [reflectedFace,h,doubledReflectSite_involutive cut μ x]

theorem su2_retrace_inv (g : SU2) : (trace (g⁻¹).val).re=(trace g.val).re := by
  change (trace (star g.val)).re=_
  rw [star_eq_conjTranspose,trace_conjTranspose]
  rfl

theorem su2_retrace_conj (g k : SU2) : (trace (k*g*k⁻¹).val).re=(trace g.val).re := by
  change (trace (k.val*g.val*(k⁻¹).val)).re=_
  have q : (k⁻¹).val*k.val=1 := congrArg Subtype.val (inv_mul_cancel k)
  rw [trace_mul_comm,← mul_assoc,q,one_mul]

def singleWilsonFactor (β : ℝ) (c : SU2 → ℝ) (g : SU2) : ℝ :=
  Real.exp (β/2*(trace g.val).re)*c g

theorem singleWilsonFactor_conj (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (g k : SU2) :
    singleWilsonFactor β c (k*g*k⁻¹)=singleWilsonFactor β c g := by
  unfold singleWilsonFactor
  rw [su2_retrace_conj,hc.classFunction]

theorem singleWilsonFactor_inv (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (g : SU2) :
    singleWilsonFactor β c g⁻¹=singleWilsonFactor β c g := by
  obtain ⟨f,_,hf⟩ := hc.smooth
  unfold singleWilsonFactor
  rw [hf,hf,su2_retrace_inv]

/-- The literal author's Wilson+cutoff product is invariant under the
translated fine reflection aligned to the arbitrary coarse AP cut. -/
theorem actual_doubled_wilsonWeight_reflection (cut : Lattice N) (μ : Fin 4)
    (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (U : GaugeField (N*2)) :
    wilsonWeight β c (doubledReflectGauge cut μ U)=wilsonWeight β c U := by
  let E : Equiv.Perm (Lattice (N*2) × Fin 4 × Fin 4) :=
    ⟨reflectedFace cut μ,reflectedFace cut μ,reflectedFace_involutive cut μ,reflectedFace_involutive cut μ⟩
  unfold wilsonWeight
  apply Fintype.prod_equiv E
  rintro ⟨x,i,j⟩
  change (if i<j then singleWilsonFactor β c (plaquette (doubledReflectGauge cut μ U) x i j) else 1) =
    (if i<j then singleWilsonFactor β c (plaquette U (reflectedFace cut μ (x,i,j)).1 i j) else 1)
  by_cases hij : i<j
  · rw [if_pos hij,if_pos hij]
    by_cases hi : i=μ
    · subst i
      rw [doubled_reflect_plaquette_first cut μ j hij.ne]
      simp only [reflectedFace,true_or,if_true]
      have h := singleWilsonFactor_conj β hc
        ((plaquette U (doubledReflectSite cut μ (x+unitStep μ)) μ j)⁻¹)
        ((U (doubledReflectSite cut μ (x+unitStep μ),μ))⁻¹)
      rw [inv_inv] at h
      rw [h,singleWilsonFactor_inv β hc]
    · by_cases hj : j=μ
      · subst j
        rw [doubled_reflect_plaquette_second cut i μ hij.ne]
        simp only [reflectedFace,or_true,if_true]
        have h := singleWilsonFactor_conj β hc
          ((plaquette U (doubledReflectSite cut μ (x+unitStep μ)) i μ)⁻¹)
          ((U (doubledReflectSite cut μ (x+unitStep μ),μ))⁻¹)
        rw [inv_inv] at h
        rw [h,singleWilsonFactor_inv β hc]
      · rw [doubled_reflect_plaquette_tangent cut μ i j hi hj]
        simp [reflectedFace,hi,hj]
  · rw [if_neg hij,if_neg hij]

#print axioms doubled_reflect_plaquette_first
#print axioms doubled_reflect_plaquette_second
#print axioms reflectedFace_involutive
#print axioms su2_retrace_inv
#print axioms actual_doubled_wilsonWeight_reflection
end
end Paper

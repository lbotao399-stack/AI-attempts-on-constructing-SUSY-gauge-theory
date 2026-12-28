import LocalBounds.RightBrackets
/-! Complex conjugation exchanges the two chiral actions on the
same field space and converts an ordinary derivative to a dotted one. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

def Compose.flipSpin : SL2 →* SL2 where
  toFun g := ⟨dottedMatrix g,by rw [Matrix.det_fin_two]; exact dotted_determinant g⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change dottedMatrix 1 i j = (1:Mat2) i j
    simp [dottedMatrix,Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change dottedMatrix (g*h) i j = (dottedMatrix g * dottedMatrix h) i j
    simp [dottedMatrix,Matrix.mul_apply,Fin.sum_univ_two]

theorem Compose.flip_entry (g : SL2) (i j : Fin 2) :
    dottedMatrix (flipSpin g) i j = (g:Mat2) i j :=
  starRingEnd_self_apply ((g:Mat2) i j)

theorem Compose.flip_involutive (g : SL2) : flipSpin (flipSpin g) = g := by
  apply Subtype.ext
  exact Matrix.ext (flip_entry g)

def Compose.flipAction (A : SL2 →* (V ≃ₗ[ℂ] V)) := A.comp flipSpin

theorem Compose.flip_action (g : SL2) : flipAction A (flipSpin g) = A g := by
  rw [flipAction,MonoidHom.comp_apply,flip_involutive]

def Compose.flipIndex (i : entryIndex) : entryIndex := (!i.1,i.2)

theorem Compose.flip_word (g : SL2) (w : List entryIndex) :
    entryProduct (flipSpin g) w = entryProduct g (w.map flipIndex) := by
  have eq : slotEntry (flipSpin g) = slotEntry g ∘ flipIndex := by
    funext i
    rcases i with ⟨b,j,k⟩
    cases b
    · rfl
    · exact flip_entry _ _ _
  simp only [entryProduct,eq,List.map_map]

theorem Compose.flip_orbit (poly : tensorOrbits A) : tensorOrbits (flipAction A) := by
  intro x
  obtain ⟨n,w,a,h⟩ := poly x
  refine ⟨n,fun i => (w i).map flipIndex,a,?_⟩
  intro g
  simp only [flipAction,MonoidHom.comp_apply,h,flip_word]

theorem Compose.flip_e (u : ℂ) : flipSpin (curveE u) = curveE (conj u) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change dottedMatrix (curveE u) i j = (curveE (conj u):Mat2) i j
  fin_cases i <;> fin_cases j <;> simp [curveE,dottedMatrix]

theorem Compose.flip_f (u : ℂ) : flipSpin (curveF u) = curveF (conj u) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change dottedMatrix (curveF u) i j = (curveF (conj u):Mat2) i j
  fin_cases i <;> fin_cases j <;> simp [curveF,dottedMatrix]

theorem Compose.jet_swap {f : ℂ → ℂ} {a b : ℂ} (h : complexJet f a b) :
    complexJet (fun u => f (conj u)) b a := by
  intro r
  simpa only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply,add_comm] using h (conj r)

theorem Compose.orbit_columns (poly : tensorOrbits A) (h : dottedTangent P X)
    (swap : ∀ u, flipSpin (P u) = P (conj u)) (x : V) (l : V →ₗ[ℂ] ℂ) :
    complexJet (fun u => l (A (P u) x)) (l (dottedGenerator (flip_orbit poly) h x))
      (l (dottedGenerator poly h x)) := by
  obtain ⟨a,d⟩ := generator_change poly h x l
  obtain ⟨b,e⟩ := generator_change (flip_orbit poly) h x l
  simp only [flipAction,MonoidHom.comp_apply,swap] at e
  have eq := jet_unique (jet_swap d) e
  rw [eq] at d
  exact d

#print axioms XuGap.Compose.flip_entry
#print axioms XuGap.Compose.flip_involutive
#print axioms XuGap.Compose.flip_action
#print axioms XuGap.Compose.flip_word
#print axioms XuGap.Compose.flip_orbit
#print axioms XuGap.Compose.flip_e
#print axioms XuGap.Compose.flip_f
#print axioms XuGap.Compose.jet_swap
#print axioms XuGap.Compose.orbit_columns
end XuGap

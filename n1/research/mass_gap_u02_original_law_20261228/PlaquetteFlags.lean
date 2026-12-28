import XuGap.IndexSymmetry
import XuGap.OriginalFlags

/-!
# Hard flags from the literal plaquette threshold

A selected site may be any one of the four corners of a failed
plaquette. A tie is assigned to the lower branch.
-/

noncomputable section
open Matrix Set
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualMicroscopicRowsU01

variable {n : ℕ} [NeZero n]

def faceChord (U : Config n) (x : Site n) (i j : Fin 4) : ℝ :=
  ‖(1:Mat2) - plaquette U x i j‖

def faceTouches (A : Set (Site n)) (x : Site n) (i j : Fin 4) : Prop :=
  x ∈ A ∨ advance x i ∈ A ∨ advance x j ∈ A ∨ advance (advance x i) j ∈ A

def roughAt (A : Set (Site n)) (t : ℝ) : Set (Config n) :=
  {U | ∃ x i j, i < j ∧ faceTouches A x i j ∧ t < faceChord U x i j}

theorem faceChord_continuous (x : Site n) (i j : Fin 4) :
    Continuous (fun U : Config n => faceChord U x i j) :=
  (continuous_const.sub (ActualU1GaugeContinuityU01.plaquette_continuous x i j)).norm

theorem roughAt_open (A : Set (Site n)) (t : ℝ) : IsOpen (roughAt A t) := by
  rw [isOpen_iff_forall_mem_open]
  rintro U ⟨x,i,j,ho,ha,ht⟩
  exact ⟨{V | t < faceChord V x i j},fun _ hv => ⟨x,i,j,ho,ha,hv⟩,
    isOpen_lt continuous_const (faceChord_continuous _ _ _),ht⟩

def roughRule (A : (k : ℕ) → (Fin k → Bool) → Set (Site n))
    (t : (k : ℕ) → (Fin k → Bool) → ℝ) : FlagRule (Config n) :=
  hardFlags (fun k b => roughAt (A k b) (t k b))
    (fun _ _ => (roughAt_open _ _).measurableSet)

theorem originalChange_face (G : Site n → SU2) (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquetteGroup (originalChange G U) x i j = G x * plaquetteGroup U x i j * (G x)⁻¹ := by
  simp only [plaquetteGroup,originalChange,advance_comm x i j]
  group

theorem faceChord_invariant (G : Site n → SU2) (U : Config n) (x : Site n) (i j : Fin 4) :
    faceChord (originalChange G U) x i j = faceChord U x i j := by
  have he : faceChord (originalChange G U) x i j ^ 2 = faceChord U x i j ^ 2 := by
    rw [faceChord,faceChord,← plaquette_group_matrix,← plaquette_group_matrix,
      fundamental_chord_sq,fundamental_chord_sq,originalChange_face,fund_mul,fund_mul,
      fund_inv,traceReal,traceReal,trace_mul_cycle,fund_unitaryL,one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem roughAt_invariant (G : Site n → SU2) (U : Config n) (A : Set (Site n)) (t : ℝ) :
    originalChange G U ∈ roughAt A t ↔ U ∈ roughAt A t := by
  simp only [roughAt,mem_setOf_eq,faceChord_invariant]

theorem roughAt_cutoff (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : originalActive r U) (A : Set (Site r.geometry.n)) {t : ℝ} (ht : 1/120 ≤ t) :
    U ∉ roughAt A t := by
  rintro ⟨x,i,j,ho,_,he⟩
  exact (not_lt.mpr ht) (he.trans (actual_plaquette_admitted r.beta U h x i j ho))

end XuGap

#print axioms XuGap.faceChord_continuous
#print axioms XuGap.roughAt_open
#print axioms XuGap.originalChange_face
#print axioms XuGap.faceChord_invariant
#print axioms XuGap.roughAt_invariant
#print axioms XuGap.roughAt_cutoff

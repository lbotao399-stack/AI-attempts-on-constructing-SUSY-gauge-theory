import UV20Coordinates
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
Exact product Haar disintegration on the FREE/LAST ternary coordinate
space. No effective gauge law is assumed to factorize.
-/
open MeasureTheory MeasureTheory.Measure
namespace UV20Coordinates
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

def FreeP {n : ℕ} (e : Link n) : Prop := e.1.2 ≠ digit e.2 2
instance {n : ℕ} : DecidablePred (FreeP (n:=n)) := fun e => by unfold FreeP; infer_instance
abbrev Free (n : ℕ) := {e : Link n // FreeP e}
abbrev Last (n : ℕ) := {e : Link n // ¬ FreeP e}

def firstFree {n : ℕ} (l : Last n) : Free n :=
  ⟨((l.val.1.1,digit l.val.2 0),l.val.2),digit_zero_ne_last _⟩

def secondFree {n : ℕ} (l : Last n) : Free n :=
  ⟨((l.val.1.1,digit l.val.2 1),l.val.2),digit_one_ne_last _⟩

def fiberForward {n : ℕ} (v : (Free n → G) × (Last n → G)) :
    (Free n → G) × (Last n → G) :=
  (v.1,fun l => (v.1 (firstFree l) * v.1 (secondFree l)) * v.2 l)

theorem fixed_fiber_preserving {n : ℕ} (f : Free n → G) :
    MeasurePreserving (fun v : Last n → G => fun l =>
      (f (firstFree l) * f (secondFree l)) * v l)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  exact measurePreserving_pi (fun _ : Last n => μ) (fun _ => μ)
    (fun l => measurePreserving_mul_left μ (f (firstFree l) * f (secondFree l)))

theorem fiberForward_preserves (n : ℕ) :
    MeasurePreserving (fiberForward (G:=G) (n:=n))
      ((Measure.pi fun _ : Free n => μ).prod (Measure.pi fun _ : Last n => μ))
      ((Measure.pi fun _ : Free n => μ).prod (Measure.pi fun _ : Last n => μ)) := by
  unfold fiberForward
  refine (MeasurePreserving.id (Measure.pi fun _ : Free n => μ)).skew_product
    (g := fun (f : Free n → G) (v : Last n → G) l => (f (firstFree l) * f (secondFree l)) * v l) ?_ ?_
  · apply measurable_pi_lambda
    intro l
    exact (((measurable_pi_apply (firstFree l)).comp measurable_fst).mul
      ((measurable_pi_apply (secondFree l)).comp measurable_fst)).mul
      ((measurable_pi_apply l).comp measurable_snd)
  · exact Filter.Eventually.of_forall fun f => (fixed_fiber_preserving μ f).map_eq

noncomputable def splitEquiv (n : ℕ) :
    Fine (G:=G) n ≃ᵐ ((Free n → G) × (Last n → G)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link n => G) FreeP

omit [Group G] [MeasurableMul₂ G] [μ.IsMulLeftInvariant] in
theorem split_preserves (n : ℕ) :
    MeasurePreserving (splitEquiv (G:=G) n)
      (Measure.pi fun _ : Link n => μ)
      ((Measure.pi fun _ : Free n => μ).prod (Measure.pi fun _ : Last n => μ)) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : Link n => μ) FreeP

omit [MeasurableMul₂ G] in
theorem split_forward (n : ℕ) (U : Fine (G:=G) n) :
    splitEquiv n (forward U) = fiberForward (splitEquiv n U) := by
  change ((fun f : Free n => forward U f.val), (fun l : Last n => forward U l.val)) = _
  apply Prod.ext
  · funext f
    change forward U f.val = U f.val
    exact if_neg f.property
  · funext l
    rcases l with ⟨⟨⟨x,d⟩,i⟩,hl⟩
    have h : d = digit i 2 := by
      exact not_ne_iff.mp hl
    subst d
    simp [forward,fiberForward,triple,firstFree,secondFree,splitEquiv]

theorem forward_preserves (n : ℕ) :
    MeasurePreserving (forward (G:=G) (n:=n))
      (Measure.pi fun _ : Link n => μ) (Measure.pi fun _ : Link n => μ) := by
  have h := (MeasurePreserving.symm (splitEquiv (G:=G) n) (split_preserves (G:=G) μ n)).comp
    ((fiberForward_preserves μ n).comp (split_preserves (G:=G) μ n))
  convert h using 1
  funext U
  simp only [Function.comp_apply]
  rw [← split_forward]
  exact ((splitEquiv (G:=G) n).symm_apply_apply _).symm

abbrev CoarseLink (n : ℕ) := Site n × Fin 4

def lastEquiv (n : ℕ) : Last n ≃ CoarseLink n where
  toFun l := (l.val.1.1,l.val.2)
  invFun c := ⟨((c.1,digit c.2 2),c.2),fun h => h rfl⟩
  left_inv := by
    intro l
    rcases l with ⟨⟨⟨x,d⟩,i⟩,h⟩
    have e : d = digit i 2 := not_ne_iff.mp h
    subst d
    rfl
  right_inv c := rfl

def coarseTriple {n : ℕ} (U : Fine (G:=G) n) : CoarseLink n → G :=
  fun e => triple U e.1 e.2

/-- The actual coarse triples have product Haar probability, with the
free link coordinates independent under the reference measure. -/
theorem coarseTriple_preserves (n : ℕ) :
    MeasurePreserving (coarseTriple (G:=G) (n:=n))
      (Measure.pi fun _ : Link n => μ) (Measure.pi fun _ : CoarseLink n => μ) := by
  have h' := (measurePreserving_piCongrLeft (fun _ : CoarseLink n => μ) (lastEquiv n)).comp
    ((measurePreserving_snd (μ:=Measure.pi fun _ : Free n => μ)
      (ν:=Measure.pi fun _ : Last n => μ)).comp
      ((split_preserves (G:=G) μ n).comp (forward_preserves (G:=G) μ n)))
  convert h' using 1
  funext U e
  change triple U e.1 e.2 = forward U ((e.1,digit e.2 2),e.2)
  simp [forward]

#print axioms coarseTriple_preserves
#print axioms fixed_fiber_preserving
#print axioms fiberForward_preserves
#print axioms forward_preserves
end UV20Coordinates

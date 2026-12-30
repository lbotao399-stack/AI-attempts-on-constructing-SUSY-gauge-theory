import GridQuadrature

/-! Remove the remaining ordinary-analysis premises from (7): limiting
translated coefficients are continuous by the shared eventual modulus, then
literal finite log is continuous; compact integrability and actual 4D grid
quadrature follow. Construct the corrected two-stage scalar limit record
from limits of already-subtracted Z alone. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Filter Step17Prep.Subset Step17Prep.Exponent Step17Prep.Product Step17Prep.TranslationAverage MeasureTheory
open scoped Topology BigOperators
variable {I X : Type} {l : Filter I} [l.NeBot] [PseudoMetricSpace X]

/-- The limiting coefficient inherits uniform continuity directly from the
common eventual modulus on actual approximating coefficients. -/
theorem continuousOn_of_equi_limit (s : Set X) (fn : I → X → ℂ) (f : X → ℂ)
    (hpoint : ∀ x∈s,Tendsto (fun i => fn i x) l (𝓝 (f x)))
    (hequi : ∀ ε>0, ∃ δ>0, ∀ᶠ i in l, ∀ x∈s, ∀ y∈s, dist x y<δ → dist (fn i x) (fn i y)<ε) :
    ContinuousOn f s := by
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := hequi (ε/2) (by positivity)
  refine ⟨δ,hδ,fun x hx y hy hd => ?_⟩
  have he : dist (f x) (f y) ≤ ε/2 := by
    apply le_of_tendsto ((hpoint x hx).dist (hpoint y hy))
    exact hmod.mono (fun i hi => (hi x hx y hy hd).le)
  exact he.trans_lt (by linarith)

variable {L : Type}

theorem conv_continuousOn (s : Set X) (grade : L → Bool) (F G : X → Coeff L)
    (hf : ∀ w,ContinuousOn (fun x => F x w) s)
    (hg : ∀ w,ContinuousOn (fun x => G x w) s) (w : List L) :
    ContinuousOn (fun x => conv grade (F x) (G x) w) s := by
  unfold conv correctedValue
  generalize splits grade w = ps
  induction ps with
  | nil => exact continuousOn_const
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (((continuousOn_const (c := p.sign)).mul (hf p.removed)).mul (hg p.kept)).add ih

theorem power_continuousOn (s : Set X) (grade : L → Bool) (F : X → Coeff L)
    (hf : ∀ w,ContinuousOn (fun x => F x w) s) (n : ℕ) :
    ∀ w,ContinuousOn (fun x => power grade (F x) n w) s := by
  induction n with
  | zero => intro w; exact continuousOn_const
  | succ n ih =>
    intro w
    exact conv_continuousOn s grade F (fun x => power grade (F x) n) hf ih w

theorem log_continuousOn (s : Set X) (grade : L → Bool) (F : X → Coeff L)
    (hf : ∀ w,ContinuousOn (fun x => F x w) s) (w : List L) :
    ContinuousOn (fun x => actualLog grade (F x) w) s := by
  have ha : ∀ t,ContinuousOn (fun x => aug (F x) t) s := fun t => (hf t).sub continuousOn_const
  unfold actualLog
  simp_rw [truncLog_apply]
  generalize Finset.range w.length = ns
  induction ns using Finset.induction_on with
  | empty => exact continuousOn_const
  | @insert n ns hn ih =>
    simp only [Finset.sum_insert hn]
    exact ((continuousOn_const (c := (((-1:ℂ)^n)*((n+1:ℕ):ℂ)⁻¹))).mul
      (power_continuousOn s grade _ ha (n+1) w)).add ih

/-- The limiting translated K is genuinely continuous and integrable on the
closed physical cell, from the same source modulus on translated Z. -/
theorem ShiftedZLimit.logContinuous {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : ShiftedZLimit a0 Zn Z) (w : List Letter) :
    ContinuousOn (fun x => translatedCoeff (actualLog grade Z) x w) (cell a0) := by
  simp_rw [translatedLog]
  apply log_continuousOn
  intro t
  exact continuousOn_of_equi_limit (cell a0) _ _ (h.point t) (h.equi t)

theorem ShiftedZLimit.logIntegrable {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : ShiftedZLimit a0 Zn Z) (w : List Letter) :
    IntegrableOn (fun x => translatedCoeff (actualLog grade Z) x w) (cell a0) :=
  (h.logContinuous w).integrableOn_compact (cell_compact a0)

/-- Cutoff limit (7) with ordinary quadrature discharged, requiring just the
actual vanishing microscopic spacing and physical source data. -/
theorem actual_connected_cutoff_limit_mesh (a0 : ℝ) (ha0 : 0<a0)
    (a : ℕ → ℝ) (M : ℕ → ℕ+) (C Zns : ℕ → Coeff Letter)
    (c0 : ∀ n,C n []=0) (ce : ∀ n,EvenCoeff grade (C n))
    (hns : ∀ n,UnitEven grade (Zns n)) (hnsi : ∀ n,ProductMicroInvariant (a n) (Zns n))
    (Z : Coeff Letter)
    (hZ : ShiftedZLimit a0 (fun n => (averagedFiniteSource (a n) (M n) (C n) (Zns n) (c0 n) (ce n)).oldSource) Z)
    (hmesh : ∀ᶠ n in atTop,0<a n ∧ a n*((M n).val:ℝ)=a0)
    (ha : Tendsto a atTop (𝓝 0)) (w : List Letter) :
    Tendsto (fun n => (averagedFiniteSource (a n) (M n) (C n) (Zns n) (c0 n) (ce n)).delta w)
      atTop (𝓝 (connectedCellDelta a0 Z w)) :=
  actual_connected_cutoff_limit a0 ha0 a M C Zns c0 ce hns hnsi Z hZ hmesh
    (fun t => gridAverage_riemann a0 ha0 a M hmesh ha _ (hZ.logContinuous t)) w

/-- One common physical finite trajectory of scalar assignments. Z_per and
Z_final are the already-subtracted coefficient limits on actual translated
product tests (pointwise with source uniform bounds/modulus). D and corrected
Z limits are NOT supplied in this record. -/
structure AveragedZTwoStage (a0 : ℝ) (Z : Coeff Letter) where
  a : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℕ+
  C : ℕ → ℕ → Coeff Letter
  Zns : ℕ → ℕ → Coeff Letter
  c0 : ∀ p n,C p n []=0
  ce : ∀ p n,EvenCoeff grade (C p n)
  hns : ∀ p n,UnitEven grade (Zns p n)
  hnsi : ∀ p n,ProductMicroInvariant (a p n) (Zns p n)
  perZ : ℕ → Coeff Letter
  zcut : ∀ p,ShiftedZLimit a0
    (fun n => (averagedFiniteSource (a p n) (M p n) (C p n) (Zns p n) (c0 p n) (ce p n)).oldSource) (perZ p)
  mesh : ∀ p,∀ᶠ n in atTop,0<a p n ∧ a p n*((M p n).val:ℝ)=a0
  mesh_zero : ∀ p,Tendsto (a p) atTop (𝓝 0)
  zvol : ShiftedZLimit a0 perZ Z

/-- The actual corrected limiting product-profile coefficient, determined from
already-subtracted Z, not from separately convergent scalar subtractions. -/
def connectedCorrected (a0 : ℝ) (Z : Coeff Letter) : Coeff Letter :=
  conv grade (actualExp grade (connectedCellDelta a0 Z)) Z

namespace AveragedZTwoStage
variable {a0 : ℝ} {Z : Coeff Letter} (s : AveragedZTwoStage a0 Z)

def finite (p n : ℕ) : FiniteScalarSource grade :=
  averagedFiniteSource (s.a p n) (s.M p n) (s.C p n) (s.Zns p n) (s.c0 p n) (s.ce p n)

theorem dcut (ha0 : 0<a0) (p : ℕ) (w : List Letter) :
    Tendsto (fun n => (s.finite p n).delta w) atTop (𝓝 (connectedCellDelta a0 (s.perZ p) w)) :=
  actual_connected_cutoff_limit_mesh a0 ha0 (s.a p) (s.M p) (s.C p) (s.Zns p)
    (s.c0 p) (s.ce p) (s.hns p) (s.hnsi p) (s.perZ p) (s.zcut p) (s.mesh p) (s.mesh_zero p) w

/-- Outer volume D limit from the SAME coefficient data. Compact integrability
is now proved from the source modulus at each retained period and in volume. -/
theorem dvol (ha0 : 0<a0) (w : List Letter) :
    Tendsto (fun p => connectedCellDelta a0 (s.perZ p) w) atTop (𝓝 (connectedCellDelta a0 Z w)) :=
  connected_volume_limit a0 ha0 s.perZ Z s.zvol
    (fun p t => (s.zcut p).logIntegrable t) (fun t => s.zvol.logIntegrable t) w

/-- Build the actual old/connected/corrected two-stage scalar record from
only the original normalized source limits. Both corrected coefficient limit
premises of the earlier product PSD receiver are now derived. -/
def scalarLimits (ha0 : 0<a0) : TwoStageScalarLimits grade (connectedCellDelta a0 Z) Z (connectedCorrected a0 Z) where
  cutoff := s.finite
  perD := fun p => connectedCellDelta a0 (s.perZ p)
  perZ := s.perZ
  perBar := fun p => connectedCorrected a0 (s.perZ p)
  dcut := s.dcut ha0
  zcut := fun p w => (s.zcut p).unshifted ha0.le w
  bcut := by
    intro p w
    have h := conv_tendsto grade (actualExp grade (connectedCellDelta a0 (s.perZ p))) (s.perZ p)
      (fun n => actualExp grade (s.finite p n).delta) (fun n => (s.finite p n).oldSource)
      (actualExp_tendsto grade _ _ (s.dcut ha0 p)) ((s.zcut p).unshifted ha0.le) w
    have he : (fun n => (s.finite p n).newSource w) =
        (fun n => conv grade (actualExp grade (s.finite p n).delta) (s.finite p n).oldSource w) :=
      funext fun n => congrFun (s.finite p n).correction_identity w
    rw [he]
    exact h
  dvol := s.dvol ha0
  zvol := s.zvol.unshifted ha0.le
  bvol := fun w => conv_tendsto grade (actualExp grade (connectedCellDelta a0 Z)) Z
    (fun p => actualExp grade (connectedCellDelta a0 (s.perZ p))) s.perZ
    (actualExp_tendsto grade _ _ (s.dvol ha0)) (s.zvol.unshifted ha0.le) w
end AveragedZTwoStage

#print axioms continuousOn_of_equi_limit
#print axioms log_continuousOn
#print axioms ShiftedZLimit.logIntegrable
#print axioms actual_connected_cutoff_limit_mesh
#print axioms AveragedZTwoStage.dcut
#print axioms AveragedZTwoStage.dvol
#print axioms AveragedZTwoStage.scalarLimits

/-- The same actual finite scalar support law yields limiting D's diagonal
property on the product profiles, with D now constructed from old Z. -/
theorem AveragedZTwoStage.delta_diagonal {a0 : ℝ} {Z : Coeff Letter}
    (s : AveragedZTwoStage a0 Z) (ha0 : 0<a0)
    (h : ∀ p n,DiagonalExponent (s.finite p n).delta) : DiagonalExponent (connectedCellDelta a0 Z) := by
  intro p q hp hq hsep
  exact (s.scalarLimits ha0).limitD_zero_at (p++q) (fun d n => h d n p q hp hq hsep)

/-- Final product-profile positivity with the actual connected-log-derived
D limit. The corrected joint hierarchy S' must realize the computed
product-profile coefficients; its arbitrary-joint construction is NOT proved
by this product receiver. No separately chosen D/E or corrected coefficient
limits, and no convergence of C or PC, are inputs. -/
theorem connectedProductPSD (S S' : Step18.Canonical.Hierarchy) (axis : Fin 4) (u a0 : ℝ)
    (ha0 : 0<a0)
    (s : AveragedZTwoStage a0 (wordEval S))
    (hS' : wordEval S' = connectedCorrected a0 (wordEval S))
    (hpos : YM.Analysis.NNKernel (Step18.Canonical.halfGram S Step18.Canonical.actualJointTensor
      Step18.Canonical.targetLabelReflection axis u))
    (hdiag : ∀ p n,DiagonalExponent (s.finite p n).delta)
    (hreflect : ∀ p n,Reflects (reflectLetter axis u) (s.finite p n).delta) :
    YM.Analysis.NNKernel (fun w v : Half axis u => Step18.Canonical.halfGram S'
      Step18.Canonical.actualJointTensor Step18.Canonical.targetLabelReflection axis u (toHalf w) (toHalf v)) := by
  let D := connectedCellDelta a0 (wordEval S)
  have hlim := s.scalarLimits ha0
  apply actualExp_PSD S S' axis u D hpos
  · intro w
    exact congrFun hS' w
  · exact hlim.limitD_zero
  · exact hlim.limitD_even
  · exact s.delta_diagonal ha0 hdiag
  · exact (s.scalarLimits ha0).limitD_reflect (reflectLetter axis u) hreflect

#print axioms AveragedZTwoStage.delta_diagonal
#print axioms connectedProductPSD
end Step17Prep.Log

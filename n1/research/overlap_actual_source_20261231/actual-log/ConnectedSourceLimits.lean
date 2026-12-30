import CellAveragingLimit

/-! The actual D-limit (7) receiver: common translated already-subtracted Z
coefficients, compact-cell uniformity from the source bounds, fixed-profile
Riemann quadrature, then cutoff→volume. No convergence of C or PC is a premise.
-/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Step17Prep.Exponent Step17Prep.Product Step17Prep.TranslationAverage Step18.Canonical Filter MeasureTheory
open scoped Topology BigOperators

/-- Exact source obligations for translated already-subtracted Z on the fixed
compact physical cell. Pointwise convergence and common eventual coefficient
bound/modulus are the translated local jet estimates in Limits/Translations
§3. Neither K nor C limits are postulated. -/
structure ShiftedZLimit (a0 : ℝ) (Zn : ℕ → Coeff Letter) (Z : Coeff Letter) : Prop where
  point : ∀ w, ∀ x∈cell a0,Tendsto (fun n => translatedCoeff (Zn n) x w) atTop (𝓝 (translatedCoeff Z x w))
  equi : ∀ w ε,0<ε → ∃ δ>0,∀ᶠ n in atTop,∀ x∈cell a0,∀ y∈cell a0,dist x y<δ →
    dist (translatedCoeff (Zn n) x w) (translatedCoeff (Zn n) y w)<ε
  bound : ∀ w,∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,∀ x∈cell a0,‖translatedCoeff (Zn n) x w‖≤B

/-- All translated K coefficients converge uniformly, as a result of the
finite polynomial logarithm and compact net of translated Z coefficients. -/
theorem ShiftedZLimit.logUniform {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : ShiftedZLimit a0 Zn Z) (w : List Letter) :
    UniformData (cell a0) atTop (fun n x => translatedCoeff (actualLog grade (Zn n)) x w)
      (fun x => translatedCoeff (actualLog grade Z) x w) := by
  simp_rw [translatedLog]
  apply uniform_log
  intro t
  exact uniformData_of_equi (cell a0) (cell_compact a0) _ _ (h.point t) (h.equi t) (h.bound t)

/-- The unshifted coefficient is the zero translate, in the same data. -/
theorem translatedCoeff_zero (F : Coeff Letter) : translatedCoeff F 0 = F := by
  funext w
  unfold translatedCoeff pullback
  rw [show WithLp.toLp 2 (0:Coordinates) = (0:Paper.Space) from rfl]
  have he : translateLetter 0 = id := funext translateLetter_zero
  rw [he,List.map_id]

theorem ShiftedZLimit.unshifted {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : ShiftedZLimit a0 Zn Z) (ha : 0≤a0) (w : List Letter) :
    Tendsto (fun n => Zn n w) atTop (𝓝 (Z w)) := by
  have hz : (0:Coordinates) ∈ cell a0 := ⟨le_rfl,fun _ => ha⟩
  simpa only [translatedCoeff_zero] using h.point w 0 hz

/-- The actual continuum average K−unshifted K defines D from already
subtracted Z, not from either divergent scalar extraction. -/
def connectedCellDelta (a0 : ℝ) (Z : Coeff Letter) : Coeff Letter := fun w =>
  cellAverage a0 (fun x => translatedCoeff (actualLog grade Z) x w) - actualLog grade Z w

/-- Exactly the fixed-period cutoff limit in Translations (7). The pure
quadrature supplier only concerns continuous limiting translated log Z; the
moving-grid replacement error and log uniformity are proved. C_n is not
required to have a common limit, and neither is P_N C_n. -/
theorem actual_connected_cutoff_limit (a0 : ℝ) (ha0 : 0<a0)
    (a : ℕ → ℝ) (M : ℕ → ℕ+) (C Zns : ℕ → Coeff Letter)
    (c0 : ∀ n,C n []=0) (ce : ∀ n,EvenCoeff grade (C n))
    (hns : ∀ n,UnitEven grade (Zns n)) (hnsi : ∀ n,ProductMicroInvariant (a n) (Zns n))
    (Z : Coeff Letter)
    (hZ : ShiftedZLimit a0 (fun n => (averagedFiniteSource (a n) (M n) (C n) (Zns n) (c0 n) (ce n)).oldSource) Z)
    (hmesh : ∀ᶠ n in atTop,0<a n ∧ a n*((M n).val:ℝ)=a0)
    (quad : ∀ w,Tendsto (fun n => gridAverage (a n) (M n) (fun x => translatedCoeff (actualLog grade Z) x w))
      atTop (𝓝 (cellAverage a0 (fun x => translatedCoeff (actualLog grade Z) x w)))) (w : List Letter) :
    Tendsto (fun n => (averagedFiniteSource (a n) (M n) (C n) (Zns n) (c0 n) (ce n)).delta w)
      atTop (𝓝 (connectedCellDelta a0 Z w)) := by
  let A (n : ℕ) := averagedFiniteSource (a n) (M n) (C n) (Zns n) (c0 n) (ce n)
  let K (n : ℕ) := actualLog grade (A n).oldSource
  let Klim := actualLog grade Z
  have hun := (hZ.logUniform w).unif
  have havg : Tendsto (fun n => gridAverage (a n) (M n) (fun x => translatedCoeff (K n) x w))
      atTop (𝓝 (cellAverage a0 (fun x => translatedCoeff Klim x w))) :=
    gridAverage_tendsto_of_uniform a0 a M _ _ hmesh hun (quad w)
  have hK : Tendsto (fun n => K n w) atTop (𝓝 (Klim w)) :=
    actualLog_tendsto grade Z (fun n => (A n).oldSource) (hZ.unshifted ha0.le) w
  have he : (fun n => (A n).delta w) = (fun n => gridAverage (a n) (M n) (fun x => translatedCoeff (K n) x w)-K n w) := by
    funext n
    have hi := congrFun (actual_connected_average (a n) (M n) (C n) (Zns n)
      (c0 n) (ce n) (hns n) (hnsi n)) w
    rw [gridAverage_coeff]
    exact hi
  change Tendsto (fun n => (A n).delta w) atTop _
  rw [he]
  exact havg.sub hK

/-- Exactly the outer volume limit in (7), using the same compact-cell
uniformity and ordinary integrability of the limiting coefficients. -/
theorem connected_volume_limit (a0 : ℝ) (ha0 : 0<a0)
    (Zp : ℕ → Coeff Letter) (Z : Coeff Letter) (hZ : ShiftedZLimit a0 Zp Z)
    (hint : ∀ p w, IntegrableOn (fun x => translatedCoeff (actualLog grade (Zp p)) x w) (cell a0))
    (hinf : ∀ w, IntegrableOn (fun x => translatedCoeff (actualLog grade Z) x w) (cell a0)) (w : List Letter) :
    Tendsto (fun p => connectedCellDelta a0 (Zp p) w) atTop (𝓝 (connectedCellDelta a0 Z w)) := by
  have havg := cellAverage_tendsto_of_uniform a0 ha0
    (fun p x => translatedCoeff (actualLog grade (Zp p)) x w)
    (fun x => translatedCoeff (actualLog grade Z) x w) (fun p => hint p w) (hinf w) (hZ.logUniform w).unif
  have hK := actualLog_tendsto grade Z Zp (hZ.unshifted ha0.le) w
  exact havg.sub hK

#print axioms ShiftedZLimit.logUniform
#print axioms ShiftedZLimit.unshifted
#print axioms actual_connected_cutoff_limit
#print axioms connected_volume_limit
end Step17Prep.Log

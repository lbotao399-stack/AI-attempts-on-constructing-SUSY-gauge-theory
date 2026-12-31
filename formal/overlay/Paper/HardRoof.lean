import Paper.BareWord
import YM.CF.Skye.Pine

/-! # The flow repair is the identity on the closed plaquette set

The same pointwise formula therefore integrates over the full product
with all random labels, even when a plaquette is at the threshold. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Phase YM.CF.Paige
open YM.CF.Spire YM.CF.Brace YM.CF.Drapes YM.CF.Peaks YM.CF.Scroll YM.CF.Vault
open MeasureTheory Filter
open scoped Topology
open YM.CF.Skye

theorem hard_flags {u t : ℝ} (h : t ≤ u) {U : GaugeField (N*2)} (w : U ∈ hardSet _ t) :
    YM.RG.flags u (fieldEquiv _ U) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨p,_,b⟩ := (YM.RG.flags_spec ..).mp hx
  exact (not_lt_of_ge ((w p).trans h)) b

/-- On the entire allowed set, every choice of the random labels
gives back the original field. -/
theorem unchanged {u t d : ℝ} {r : ℕ} {L : Orbit N → Pane N}
    (l : Roof N u d r L) (h : t ≤ u) {U : GaugeField (N*2)}
    (w : U ∈ hardSet _ t) (v : Ids N) : L (fieldEquiv _ U,v) = fieldEquiv _ U := by
  funext i
  exact l.lamp _ v i (by rw [hard_flags h w]; simp)

/-- No loss by a factor of two is required for the actual repair rule. -/
theorem roof_guard {u t d e : ℝ} {r : ℕ} {L : Orbit N → Pane N}
    (l : Roof N u d r L) (h : t ≤ u) (p : d ≤ e)
    (U : GaugeField (N*2)) (w : U ∈ hardSet _ t) :
    Guard (fun z => toE (U z)) e := by
  let v := Classical.choice (inferInstance : Nonempty (Ids N))
  have z := (l.paid (fieldEquiv _ U,v)).shrink p
  rw [unchanged l h w] at z
  exact z

theorem labels_integral (f : Pane N → ℂ) :
    (∫ V : Orbit N, f V.1 ∂(YM.Wilson.prior group (More N)).prod (depot N)) =
      ∫ V, f V ∂YM.Wilson.prior group (More N) := by
  rw [integral_fun_fst,probReal_univ,one_smul]

variable {L m B : ℕ+} {j : ℕ} {o : Odd L.val} {Y : Pricing j L o (Thread j)}
    {e : ℝ} {P : Grasp Y B e} (K : Pearl P) (k : P.roundZ ≤ (CSide m B).val)
    {M : Male} (a : M.val = 1)
    {t u d : ℝ} {r : ℕ} {T : Orbit (CSide m B) → Pane (CSide m B)}
    (l : Roof (CSide m B) u d r T) (h : t ≤ u) (p : d ≤ e) (v : 0 < t)
    (F : Skin m B → ℝ) (f : Continuous F)
include K k a l h p v f

/-- The initial flow vacuum with all auxiliary labels integrated. -/
theorem roof_positive :
    0 < ∫ V : Orbit (CSide m B), inner ℂ (mateK _) (initial P M t F V.1)
      ∂(YM.Wilson.prior group (CSide m B * 2)).prod (depot (CSide m B)) := by
  rw [integral_fun_fst (fun U => inner ℂ (mateK _) (initial P M t F U)),
    probReal_univ,one_smul]
  exact initial_positive K k a (roof_guard l h p) F f v

/-- Ordered insertions on the same orbit measure and at the actual threshold. -/
theorem roof_word {O : GaugeField (CSide m B * 2) → Grassmann (CSide m B)} (w : Tame O) :
    let μ := (YM.Wilson.prior group (CSide m B * 2)).prod (depot (CSide m B))
    let n := fun V : Orbit (CSide m B) => inner ℂ (mateK _)
      (acts (sourceOperator (O ((fieldEquiv _).symm V.1))) (initial P M t F V.1))
    let Z := ∫ V : Orbit (CSide m B), inner ℂ (mateK _) (initial P M t F V.1) ∂μ
    Integrable n μ ∧ 0 < Z ∧
    (∫ U, (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
      overlap (opposite (CSide m B)) (fermionLinks U)) * O U) ∂gaugeMeasure (CSide m B * 2)) /
    (∫ U, (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
      overlap (opposite (CSide m B)) (fermionLinks U))) ∂gaugeMeasure (CSide m B * 2)) =
      (∫ V, n V ∂μ) / Z := by
  intro μ n Z
  obtain ⟨b,_,q⟩ := initial_quotient K k a (roof_guard l h p) F f v w
  refine ⟨b.comp_fst _,roof_positive K k a l h p v F f,?_⟩
  unfold n μ Z
  rw [labels_integral (fun V => inner ℂ (mateK _)
        (acts (sourceOperator (O ((fieldEquiv _).symm V))) (initial P M t F V))),
      labels_integral (fun V => inner ℂ (mateK _) (initial P M t F V))]
  exact q

end
end Paper.Occupied

import Recon.Proof.FormAtWords
import Recon.Proof.HeatCalculus
import Recon.Proof.Slab
import Recon.Proof.WordDensity
import Recon.Proof.WordHeat

/-! # The node `FormOfLabel`, from `DensityBound`

`P ε` is given between words by the value at zero of the density of `V` with the margins `ε` (`IsForm`). For `ε ≤ 1` it exists by `DensityBound`
and `exists_operator`, for `ε > 1` it is `P 1` between heat operators. A word moved in time is a heat operator applied to the word, which gives the
semigroup law. The density at the point `x` is the density at zero of the words translated by `-x`, which gives `Represents`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

-- In the original namespace this name denoted the label type.
local notation "LatticeGap.Label" => Label

namespace Recon

namespace OfLabel


open WordSpaceForm Near Late

/-! ### Moved words -/

theorem shw_shw (y z : E4) (l : Wd Label) : shw y (shw z l) = shw (z + y) l := by
  rw [shw, shw, shw, List.map_map]
  congr 1; funext p
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  simp only [Function.comp_apply, sh_apply]
  congr 1; abel

/-- The reflected word moves by the reflected vector. -/
theorem refl_shw (o : Ops Label) (y : E4) (l : Wd Label) : rw' o (shw y l) = shw (FieldNodes.flip y) (rw' o l) := by
  simp only [rw', shw, List.map_reverse, List.map_map]
  congr 2; funext p
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  simp only [Function.comp_apply, refl_apply, sh_apply]
  rw [flip_sub, FieldNodes.flip_flip]

theorem shw_pos {y : E4} (hy : 0 ≤ y 0) {F : Wd Label} (pF : Positive F) : Positive (shw y F) :=
  ⟨shw_ordered pF.1, fun p hp x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have := pF.2 r hr _ (sh_support hx)
    rw [PiLp.sub_apply] at this; linarith⟩

theorem space_zero (a : E4) : (space a) 0 = 0 := by simp [space, e0]

theorem flip_split (t : ℝ) (a : E4) : FieldNodes.flip (t • e0 - space a) = -(t • e0) - space a := by
  rw [flip_sub, flip_time]
  congr 1
  rw [FieldNodes.flip, space_zero]; simp

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label} {K : Space S o} {U : PoincareRep K.H} {κ : ℝ → Test}

/-- A move in space and then in time, on the vectors. -/
theorem move_vec (ax : Axioms S G o) (ac : Acts K U) (sp : U.SpectrumIn forwardCone) (hκ : IsHeat κ) {t : ℝ} (ht : 0 < t) (a : E4) {F : Wd Label}
    (pF : Positive F) : heat U κ t (U.trans (-space a) (K.cls F)) = K.cls (shw (t • e0 - space a) F) := by
  have z : (-space a) 0 = 0 := by rw [PiLp.neg_apply, space_zero, neg_zero]
  rw [ac.space _ F _ z pF (shw_moved _ _), ← wordHeat S G o ax K U ac sp κ hκ t ht _ _ (shw_pos z.ge pF) (shw_moved _ _), shw_shw]
  congr 2; abel

/-! ### The density at zero -/

/-- `w` is a density of `V` for times below `δ`, between the words `F` and `L` with the margins `ε`. -/
def IsDens (S : Schwinger Label) (o : Ops Label) (V : LatticeGap.Label) (ε δ : ℝ) (F L : Wd Label) (w : E4 → ℂ) : Prop :=
  ContinuousOn w {x | |x 0| < δ} ∧ ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < δ) →
    val S (rw' o (shw (ε • e0) F) ++ (V, h) :: shw (ε • e0) L) = ∫ x, h x * w x

theorem IsDens.mono {V : LatticeGap.Label} {ε δ δ' : ℝ} {F L : Wd Label} {w : E4 → ℂ} (hw : IsDens S o V ε δ F L w) (h : δ' ≤ δ) :
    IsDens S o V ε δ' F L w :=
  ⟨hw.1.mono fun _ hx => lt_of_lt_of_le hx h, fun f c s => hw.2 f c fun x hx => (s x hx).trans_le h⟩

/-- The value at zero is unique, also for different `δ`. -/
theorem IsDens.unique {V : LatticeGap.Label} {ε δ δ' : ℝ} {F L : Wd Label} {w w' : E4 → ℂ} (d : 0 < δ) (d' : 0 < δ')
    (hw : IsDens S o V ε δ F L w) (hw' : IsDens S o V ε δ' F L w') : w 0 = w' 0 := by
  have a := hw.mono (min_le_left δ δ')
  have b := hw'.mono (min_le_right δ δ')
  exact slab_unique a.1 b.1 (fun f c s => by rw [← a.2 f c s, ← b.2 f c s]) 0 (by simp [d, d'])

theorem exists_dens (ax : Axioms S G o) (V : LatticeGap.Label) {ε : ℝ} (hε : 0 < ε) {F L : Wd Label} (pF : Positive F) (pL : Positive L) :
    ∃ w, ContDiffOn ℝ ∞ w {x | |x 0| < ε} ∧ IsDens S o V ε ε F L w := by
  obtain ⟨w, cw, hw⟩ := wordDensity S G o ax V ε hε F _ _ L _ pF (shw_moved _ _) (reflected o _) pL (shw_moved _ _)
  exact ⟨w, cw, cw.continuousOn, hw⟩

/-- The operator `P` is the density at zero, between words with the margins `ε`. -/
def IsForm (K : Space S o) (V : LatticeGap.Label) (ε : ℝ) (P : K.H →L[ℂ] K.H) : Prop :=
  ∀ F L, Positive F → Positive L → ∀ δ > 0, ∀ w, IsDens S o V ε δ F L w → ⟪K.cls F, P (K.cls L)⟫_ℂ = w 0

theorem IsForm.ext (ax : Axioms S G o) {V : LatticeGap.Label} {ε : ℝ} (hε : 0 < ε) {P Q : K.H →L[ℂ] K.H} (hP : IsForm K V ε P)
    (hQ : IsForm K V ε Q) : P = Q := Recon.Label.ext_words fun F L pF pL => by
  obtain ⟨w, -, hw⟩ := exists_dens ax V hε pF pL
  rw [hP F L pF pL ε hε w hw, hQ F L pF pL ε hε w hw]

/-- Heat operators on both sides make the margins larger. -/
theorem IsForm.heat (ax : Axioms S G o) (ac : Acts K U) (sp : U.SpectrumIn forwardCone) (hκ : IsHeat κ) {V : LatticeGap.Label} {ε σ : ℝ}
    (hσ : 0 < σ) {P : K.H →L[ℂ] K.H} (hP : IsForm K V ε P) : IsForm K V (ε + σ) ((heat U κ σ).comp (P.comp (heat U κ σ))) := by
  intro F L pF pL δ hδ w hw
  have hl := heatCalculus K.H U sp κ hκ
  have wh {F : Wd Label} (pF : Positive F) := wordHeat S G o ax K U ac sp κ hκ σ hσ F _ pF (shw_moved _ _)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hl.symm σ hσ, ← wh pF, ← wh pL]
  refine hP _ _ (shw_positive hσ.le pF) (shw_positive hσ.le pL) δ hδ w ⟨hw.1, fun h c s => ?_⟩
  rw [shw_shw, shw_shw, ← add_smul, add_comm σ ε]
  exact hw.2 h c s

/-- For `ε ≤ 1` the operator exists, and its norm grows at most like a power of `1/ε`. -/
theorem exists_small (hB : DensityBound Label) (ax : Axioms S G o) (ac : Acts K U) (sp : U.SpectrumIn forwardCone) (V : LatticeGap.Label) :
    ∃ (N : ℕ) (C : ℝ), ∀ ε, 0 < ε → ε ≤ 1 → ∃ P : K.H →L[ℂ] K.H, ‖P‖ ≤ C / ε ^ N ∧ IsForm K V ε P := by
  obtain ⟨N, C, hb⟩ := hB S G o ax K U ac sp V
  refine ⟨N, |C|, fun ε e0' e1 => ?_⟩
  have dn : Dense (Submodule.span ℂ (Set.range fun F : (PWd (Label := Label)) => K.cls F.1) : Set K.H) := by
    have : Set.range (fun F : (PWd (Label := Label)) => K.cls F.1) = K.cls '' {F | Positive F} := by ext v; simp
    rw [this]; exact K.dense
  choose w cw hw using fun F L : (PWd (Label := Label)) => exists_dens (o := o) ax V e0' F.2 L.2
  obtain ⟨P, nP, eP⟩ := exists_operator (fun F : (PWd (Label := Label)) => K.cls F.1) (fun F : (PWd (Label := Label)) => K.cls F.1) dn dn (fun F L => w F L 0) (C := |C| / ε ^ N)
    (by positivity) fun n m c d F L => by
      refine (hb ε e0' e1 n m c d (fun i => (F i).1) _ _ (fun j => (L j).1) _ (fun i j => w (F i) (L j))
        (fun i => ⟨(F i).2, shw_moved _ _, reflected o _⟩) (fun j => ⟨(L j).2, shw_moved _ _⟩) fun i j => ⟨cw _ _, (hw _ _).2⟩).trans ?_
      gcongr; exact le_abs_self C
  exact ⟨P, nP, fun F L pF pL δ hδ v hv => (eP ⟨F, pF⟩ ⟨L, pL⟩).trans ((hw ⟨F, pF⟩ ⟨L, pL⟩).unique e0' hδ hv)⟩

/-- The density at `x` is the density at zero of the words translated by `-x`. -/
theorem represents (ax : Axioms S G o) (ac : Acts K U) (sp : U.SpectrumIn forwardCone) (hκ : IsHeat κ) {V : LatticeGap.Label}
    {P : ℝ → K.H →L[ℂ] K.H} (hP : ∀ ε > 0, IsForm K V ε (P ε)) : Represents K U κ V P := by
  intro ε hε F F₁ F' L L₁ pF mF rF pL mL h ch sh'
  have h2 : 0 < 2 * ε := by positivity
  obtain ⟨w, -, cw, hw⟩ := exists_dens (o := o) ax V h2 pF pL
  have small {x : E4} (hx : |x 0| < ε) : |x 0| < 2 * ε := by linarith
  rw [reflected_eq rF, moved_eq mF, moved_eq mL, hw h ch fun x hx => small (sh' x hx)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport h
  swap
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have x1 := sh' x hx
  obtain ⟨a, b⟩ := abs_lt.1 x1
  have pos {t : ℝ} (ht : 0 < t) {F : Wd Label} (pF : Positive F) : Positive (shw (t • e0 - space x) F) :=
    shw_pos (by rw [PiLp.sub_apply, space_zero, time_apply, sub_zero]; exact ht.le) pF
  have add {y : E4} (hy : |y 0| < ε) : |(y + x) 0| < 2 * ε := by
    rw [PiLp.add_apply]; exact (abs_add_le _ _).trans_lt (by linarith)
  simp only
  rw [move_vec ax ac sp hκ (by linarith) x pF, move_vec ax ac sp hκ (by linarith) x pL,
    hP ε hε _ _ (pos (by linarith) pF) (pos (by linarith) pL) ε hε (fun y => w (y + x))
      ⟨cw.comp (by fun_prop) fun y hy => add hy, fun f cf sf => ?_⟩, zero_add]
  -- the word is the word with the margins `2ε`, moved by `-x`
  have sg : ∀ y ∈ tsupport (sh x f), |y 0| < 2 * ε := fun y hy => by
    simpa using add (sf _ (sh_support hy))
  have O := Recon.Label.slab_ordered h2 pF (shw_moved _ _) (reflected o _) pL (shw_moved _ _) V (sh_compact (y := x) cf) sg
  have hs : f = sh (-x) (sh x f) := SchwartzMap.ext fun y => by simp [sh_apply]
  have sa : space x = x - x 0 • e0 := rfl
  have ap (y : E4) (l m : Wd Label) (p) : shw y (l ++ p :: m) = shw y l ++ (p.1, sh y p.2) :: shw y m := by simp [shw]
  have e : rw' o (shw (ε • e0) (shw ((ε + x 0) • e0 - space x) F)) ++ (V, f) :: shw (ε • e0) (shw ((ε - x 0) • e0 - space x) L) =
      shw (-x) (rw' o (shw ((2 * ε) • e0) F) ++ (V, sh x f) :: shw ((2 * ε) • e0) L) := by
    rw [ap, ← hs]
    simp only [refl_shw, flip_split, flip_time]
    simp only [shw_shw]
    rw [sa]
    refine congrArg₂ (· ++ ·) (congrArg (shw · _) ?_) (congrArg (_ :: shw · _) ?_) <;> module
  rw [e, val_shift ax (-x) O, hw _ (sh_compact cf) sg, ← integral_add_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sh_apply, add_sub_cancel_right]

end OfLabel

open OfLabel

/-- **The node `FormOfLabel`.** -/
theorem formOfLabel (hB : DensityBound Label) : FormOfLabel Label := by
  classical
  intro S G o ax K U ac sp κ hκ V
  obtain ⟨N, C, hs⟩ := exists_small hB ax ac sp V
  choose! Q nQ hQ using hs
  let P : ℝ → K.H →L[ℂ] K.H := fun ε => if ε ≤ 1 then Q ε else (heat U κ (ε - 1)).comp ((Q 1).comp (heat U κ (ε - 1)))
  have hP : ∀ ε > 0, IsForm K V ε (P ε) := fun ε hε => by
    by_cases h : ε ≤ 1
    · simp only [P, if_pos h]; exact hQ ε hε h
    · simp only [P, if_neg h]
      have := (hQ 1 one_pos le_rfl).heat (U := U) (κ := κ) ax ac sp hκ (σ := ε - 1) (by linarith)
      rwa [add_sub_cancel] at this
  refine ⟨P, ⟨⟨N, C, fun ε h0 h1 => ?_⟩, fun ε σ hε hσ v => ?_⟩, represents ax ac sp hκ hP⟩
  · simp only [P, if_pos h1]; exact nQ ε h0 h1
  · exact congrArg (fun A : K.H →L[ℂ] K.H => A v) (((hP ε hε).heat ax ac sp hκ hσ).ext ax (by positivity) (hP _ (by positivity)))

end Recon

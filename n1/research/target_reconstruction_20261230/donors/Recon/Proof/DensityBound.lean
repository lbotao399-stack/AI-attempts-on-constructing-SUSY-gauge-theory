import Recon.Proof.FormLinear
import Recon.Proof.HeatCommutator
import Recon.Proof.PointBound
import Recon.Proof.PointKernels
import Recon.Proof.WordDensity
import Recon.Proof.WordHeat

/-! # The node `DensityBound`

With `η = ε / 2` the words moved by `ε` are the words moved by `η`, moved by `η` again. The first move is a heat operator (`WordHeat`), the second is
the slab of width `η`. So the density `Σ c̄ d w`, integrated against `∂^j h`, is `⟪e^{-ηH} u, B (∂^j h) e^{-ηH} v⟫` with the operators `B` of
`Slab`, and `HeatCommutator` bounds it. `PointBound` gives the value at zero. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

-- In the original namespace this name denoted the label type.
local notation "LatticeGap.Label" => Label

namespace Recon

namespace Dens


open WordSpaceForm Near Late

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

/-- The test functions of `HeatCommutator`. -/
def D (η : ℝ) : Set Test := {h | HasCompactSupport h ∧ ∀ x ∈ tsupport h, |x 0| ≤ η / 2}

theorem D_lin {η : ℝ} (a : ℂ) {h h' : Test} (hh : h ∈ D η) (hh' : h' ∈ D η) : a • h + h' ∈ D η := by
  have s : tsupport (a • h + h') ⊆ tsupport h ∪ tsupport h' :=
    (tsupport_add (f := ((a • h : Test) : E4 → ℂ)) (g := h')).trans (Set.union_subset_union_left _
      (closure_mono (Function.support_const_smul_subset a h)))
  exact ⟨HasCompactSupport.add (f := ((a • h : Test) : E4 → ℂ)) (hh.1.smul_left (f := fun _ => a)) hh'.1, fun x hx => (s hx).elim (hh.2 x) (hh'.2 x)⟩

/-- The operator of the smeared field between words. -/
def IsSlab (K : Space S o) (V : LatticeGap.Label) (η : ℝ) (B : Test → K.H →L[ℂ] K.H) : Prop :=
  ∀ h ∈ D η, ∀ F L, Positive F → Positive L → ⟪K.cls F, B h (K.cls L)⟫_ℂ = val S (rw' o (shw (η • e0) F) ++ (V, h) :: shw (η • e0) L)

theorem slab_linear (ax : Axioms S G o) {V : LatticeGap.Label} {η : ℝ} (hη : 0 < η) {B : Test → K.H →L[ℂ] K.H} (hB : IsSlab K V η B) (a : ℂ)
    {h h' : Test} (hh : h ∈ D η) (hh' : h' ∈ D η) : B (a • h + h') = a • B h + B h' := by
  refine Recon.Label.ext_words fun F L pF pL => ?_
  obtain ⟨w, cw, hw⟩ := wordDensity S G o ax V η hη F _ _ L _ pF (shw_moved _ _) (reflected o _) pL (shw_moved _ _)
  have s {h : Test} (hh : h ∈ D η) : ∀ x ∈ tsupport h, |x 0| < η := fun x hx => (hh.2 x hx).trans_lt (by linarith)
  have hs := D_lin a hh hh'
  rw [_root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right, hB _ hs F L pF pL, hB _ hh F L pF pL,
    hB _ hh' F L pF pL, hw _ hs.1 (s hs), hw _ hh.1 (s hh), hw _ hh'.1 (s hh'), ← integral_const_mul,
    ← integral_add ((slab_integrable cw.continuousOn hh.1 (s hh)).const_mul a) (slab_integrable cw.continuousOn hh'.1 (s hh'))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

/-- The translation law in `HeatCommutator`. -/
theorem slab_trans (ax : Axioms S G o) (ac : Acts K U) (sp : U.SpectrumIn forwardCone) (hκ : IsHeat κ) {V : LatticeGap.Label} {η : ℝ} (hη : 0 < η)
    {B : Test → K.H →L[ℂ] K.H} (hB : IsSlab K V η B) {σ : ℝ} (a : E4) (ha : |a 0| < σ) {h h' : Test} (hh : h ∈ D η) (hh' : h' ∈ D η)
    (e : ∀ x, h' (x + a) = h x) (u v : K.H) :
    ⟪heat U κ (σ + a 0) (U.trans (-space a) u), B h (heat U κ (σ - a 0) (U.trans (-space a) v))⟫_ℂ = ⟪heat U κ σ u, B h' (heat U κ σ v)⟫_ℂ := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  have σ0 : 0 < σ := (abs_nonneg _).trans_lt ha
  let T (t : ℝ) (y : E4) : K.H →L[ℂ] K.H := (heat U κ t).comp (U.trans y).toContinuousLinearEquiv.toContinuousLinearMap
  have key : ((T (σ + a 0) (-space a)).adjoint.comp (B h)).comp (T (σ - a 0) (-space a)) =
      ((heat U κ σ).adjoint.comp (B h')).comp (heat U κ σ) := by
    refine Recon.Label.ext_words fun F L pF pL => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪heat U κ (σ + a 0) (U.trans (-space a) (K.cls F)), B h (heat U κ (σ - a 0) (U.trans (-space a) (K.cls L)))⟫_ℂ = _
    have pos {t : ℝ} (ht : 0 < t) (a : E4) {F : Wd Label} (pF : Positive F) : Positive (shw (t • e0 - space a) F) :=
      shw_pos (by rw [PiLp.sub_apply, space_zero, time_apply, sub_zero]; exact ht.le) pF
    have pos' {F : Wd Label} (pF : Positive F) := shw_positive σ0.le pF
    have wh {F : Wd Label} (pF : Positive F) := wordHeat S G o ax K U ac sp κ hκ σ σ0 F _ pF (shw_moved _ _)
    rw [move_vec ax ac sp hκ (by linarith) a pF, move_vec ax ac sp hκ (by linarith) a pL, ← wh pF, ← wh pL,
      hB h hh _ _ (pos (by linarith) a pF) (pos (by linarith) a pL), hB h' hh' _ _ (pos' pF) (pos' pL)]
    have O := Recon.Label.slab_ordered hη (pos' pF) (shw_moved _ _) (reflected o _) (pos' pL) (shw_moved _ _) V hh'.1
      fun x hx => (hh'.2 x hx).trans_lt (by linarith)
    have hs : h = sh (-a) h' := SchwartzMap.ext fun x => by rw [sh_apply, sub_neg_eq_add, e]
    have sa : space a = a - a 0 • e0 := rfl
    have ap (y : E4) (l m : Wd Label) (p) : shw y (l ++ p :: m) = shw y l ++ (p.1, sh y p.2) :: shw y m := by simp [shw]
    rw [← val_shift ax (-a) O, hs]
    simp only [refl_shw, flip_split, flip_time]
    simp only [ap, shw_shw]
    rw [sa]
    refine congrArg (val S) (congrArg₂ (· ++ ·) (congrArg (shw · _) ?_) (congrArg (_ :: shw · _) ?_)) <;> module
  have := congrArg (fun A : K.H →L[ℂ] K.H => ⟪u, A v⟫_ℂ) key
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] using! this

end Dens

open Dens WordSpaceForm Near Late

/-- **The node `DensityBound`.** -/
theorem densityBound (hS : Slab Label) (hC : HeatCommutator) (_ : HeatCalculus) : DensityBound Label := by
  classical
  intro S G o ax K U ac sp V
  obtain ⟨κ, hκ, -⟩ := pointKernels
  obtain ⟨N, C₀, s, hs⟩ := hS S G o ax K U ac sp V
  obtain ⟨M, C₁, hP⟩ := pointBound s
  choose Q hQ using hC
  set R : ℝ := ∑ j ∈ Finset.range (M + 1), |Q j|
  refine ⟨N + M, |C₁| * (R * |C₀|) * 2 ^ (N + M), fun ε ε0 ε1 n m c d F F₁ F' L L₁ w hF hL hw => ?_⟩
  set η := ε / 2 with hη'
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := by linarith
  have ηε : η • (e0 : E4) + η • e0 = ε • e0 := by rw [← add_smul]; congr 1; ring
  let B : Test → K.H →L[ℂ] K.H := fun h => if hh : h ∈ D η then (hs η η0 η1 h hh.1 hh.2).choose else 0
  have sB : IsSlab K V η B := fun h hh F L pF pL => by
    simp only [B, dif_pos hh]
    exact (hs η η0 η1 h hh.1 hh.2).choose_spec.2 F _ _ L _ pF (shw_moved _ _) (reflected o _) pL (shw_moved _ _)
  have nB : ∀ h ∈ D η, ‖B h‖ ≤ |C₀| / η ^ N * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h := fun h hh => by
    simp only [B, dif_pos hh]
    refine (hs η η0 η1 h hh.1 hh.2).choose_spec.1.trans ?_
    have : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) h := apply_nonneg _ _
    gcongr; exact le_abs_self _
  set u := ∑ i, c i • K.cls (F i) with hu
  set v := ∑ j, d j • K.cls (L j) with hv
  set W : E4 → ℂ := fun x => ∑ i, ∑ j, conj (c i) * d j * w i j x with hW
  have small {x : E4} (h : |x 0| < η) : |x 0| < ε := by linarith
  have cW : ContDiffOn ℝ ∞ W {x | |x 0| < η} := ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    contDiffOn_const.mul ((hw i j).1.mono fun x hx => small hx)
  have wh {F : Wd Label} (pF : Positive F) := wordHeat S G o ax K U ac sp κ hκ η η0 F _ pF (shw_moved _ _)
  -- the integrals of the density are the operators between heat operators
  have int (h : Test) (hh : h ∈ D η) : ∫ x, h x * W x = ⟪heat U κ η u, B h (heat U κ η v)⟫_ℂ := by
    have s' : ∀ x ∈ tsupport h, |x 0| < ε := fun x hx => (hh.2 x hx).trans_lt (by linarith)
    have i1 (i j) : Integrable fun x => conj (c i) * d j * (h x * w i j x) := (slab_integrable (hw i j).1.continuousOn hh.1 s').const_mul _
    have e1 : (fun x => h x * W x) = fun x => ∑ i, ∑ j, conj (c i) * d j * (h x * w i j x) := by
      funext x
      simp only [hW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j, hu, hv, map_sum, map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => i1 i j, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨pF, mF, rF⟩ := hF i
    obtain ⟨pL, mL⟩ := hL j
    rw [integral_const_mul, ← (hw i j).2 h hh.1 s', reflected_eq rF, moved_eq mF, moved_eq mL, map_smul, map_smul, map_smul, inner_smul_left,
      inner_smul_right, ← wh pF, ← wh pL, sB h hh _ _ (shw_positive η0.le pF) (shw_positive η0.le pL), shw_shw, shw_shw, ηε, mul_assoc]
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have main := hP η η0 η1 W cW (R * (|C₀| / η ^ N) * ‖u‖ * ‖v‖) (by positivity) fun j hj i h ch sh' => by
    have hh : h ∈ Comm.slab (η / 4) := ⟨ch, sh'⟩
    have hd := Comm.slab_iter hh i
    rw [int _ ⟨hd.1, fun x hx => (hd.2 x hx).trans (by linarith)⟩]
    refine (hQ j K.H U sp κ hκ η η0 B (|C₀| / η ^ N) s nB (fun a h hh h' hh' => slab_linear ax η0 sB a hh hh')
      (fun σ _ a ha h hh h' hh' e u v => slab_trans ax ac sp hκ η0 sB a ha hh hh' e u v) i h ch sh' u v).trans ?_
    have q0 : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) h := apply_nonneg _ _
    have : Q j ≤ R := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Q j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    calc _ ≤ R / η ^ j * (|C₀| / η ^ N) * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖u‖ * ‖v‖ := by gcongr
      _ = _ := by ring
  refine main.trans ?_
  calc _ ≤ |C₁| * (R * (|C₀| / η ^ N) * ‖u‖ * ‖v‖) / η ^ M := by gcongr; exact le_abs_self _
    _ = |C₁| * (R * |C₀|) / η ^ (N + M) * ‖u‖ * ‖v‖ := by rw [pow_add]; field_simp
    _ = _ := by rw [hη', div_pow]; field_simp

end Recon

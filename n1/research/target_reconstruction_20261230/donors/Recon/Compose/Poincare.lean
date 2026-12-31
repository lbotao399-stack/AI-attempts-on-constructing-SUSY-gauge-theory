import Recon.Proof.BoostFamily
import Recon.Proof.Generated
import Recon.Proof.SpinWords
import Recon.Proof.TubeContinuation
import Recon.Stmt.Poincare

/-! # `PoincareAction` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace Poin


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Flow.zero (F : Flow H) (v : H) : F.u 0 v = v := (F.u 0).injective (by rw [← F.add, add_zero])

theorem mul_ap (f g : H ≃ₗᵢ[ℂ] H) (v : H) : (f * g) v = f (g v) := rfl

theorem sgl (a : ℝ) : (Pi.single 2 a : Fin 3 → ℝ) = ![0, 0, a] := by
  ext k; fin_cases k <;> simp [Pi.single_apply]

/-- Unitary operators that are strongly continuous, applied to a continuous family. -/
theorem cont_apply {X : Type} [TopologicalSpace X] {U : X → H ≃ₗᵢ[ℂ] H} (hU : ∀ v, Continuous fun x => U x v) {w : X → H} (hw : Continuous w) :
    Continuous fun x => U x (w x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => tendsto_iff_dist_tendsto_zero.mpr ?_
  have a := tendsto_iff_dist_tendsto_zero.mp (hw.tendsto x₀)
  have b := tendsto_iff_dist_tendsto_zero.mp ((hU (w x₀)).tendsto x₀)
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) (by simpa using a.add b)
  refine (dist_triangle _ (U x (w x₀)) _).trans (add_le_add (le_of_eq ?_) le_rfl)
  exact (U x).dist_map _ _

theorem mem_cj {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) : (cj A).1 ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  have := congrArg (fun M : M2 => M.map (starRingEnd ℂ)) (Matrix.mem_unitaryGroup_iff.mp h)
  simp only [Matrix.map_mul] at this
  convert! this using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem mem_inv {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) : (A⁻¹).1 = A.1ᴴ ∧ (A⁻¹).1 ∈ unitaryGroup (Fin 2) ℂ := by
  have e : (A⁻¹).1 = A.1ᴴ := by
    have h1 : A.1ᴴ * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp h
    have h2 : A.1 * (A⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    calc (A⁻¹).1 = A.1ᴴ * A.1 * (A⁻¹).1 := by rw [h1, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h2, mul_one]
  refine ⟨e, ?_⟩
  rw [e]
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp h

/-! ## Words -/

theorem turned_unique {o : Ops Label} {A B : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {l l' l'' : Wd Label}
    (h : Turned o A B l l') (h' : Turned o A B l l'') : l' = l'' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  rw [BoostFam.turned_eq hR h, BoostFam.turned_eq hR h']

theorem turned_comp {o : Ops Label} {A B A' B' : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {l l' l'' : Wd Label}
    (h : Turned o A B l l') (h' : Turned o A' B' l' l'') : Turned o (A' * A) (B' * B) l l'' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  induction h generalizing l'' with
  | nil => cases h'; exact .nil
  | @cons p q l l' h _ ih =>
    cases h' with
    | @cons _ r _ l'' h' t =>
      refine .cons ⟨?_, fun x x' e => ?_⟩ (ih t)
      · rw [h'.1, h.1, ← Module.End.mul_apply, ← map_mul]; rfl
      · rw [h'.2 (R x) x' ?_, h.2 x (R x) (hR x)]
        rw [hR, e, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]

/-- A rotation of space keeps the times. -/
theorem turned_positive {o : Ops Label} {A : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) {l l' : Wd Label} (h : Turned o A (cj A) l l') (p : Positive l) :
    Positive l' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A (cj A) hA (mem_cj hA)
  have time (x) : R.symm x 0 = x 0 := by
    have := (euclid_spin (B' := cj A) rfl hA (hR (R.symm x))).1
    rw [R.apply_symm_apply] at this; exact this.symm
  have s {f : Test} {x} (hx : x ∈ tsupport (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f)) : R.symm x ∈ tsupport f :=
    FieldNodes.tsupport_preimage f R.symm.continuous hx
  rw [BoostFam.turned_eq hR h]
  refine ⟨⟨fun q hq => ?_, ?_⟩, fun q hq x hx => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact (p.1.1 r hr).comp_homeomorph R.symm.toHomeomorph
  · rw [List.pairwise_map]
    refine p.1.2.imp fun {a b} h x hx y hy => ?_
    rw [← time x, ← time y]; exact h _ (s hx) _ (s hy)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    rw [← time x]; exact p.2 r hr _ (s hx)

/-! ## The matrices -/

theorem aa_boost (t : ℝ) : (aa t).1 = boost 2 t := by
  have e1 : Complex.cosh (t / 2) + Complex.sinh (t / 2) = (Real.exp (t / 2) : ℂ) := by rw [Complex.cosh_add_sinh]; push_cast; rfl
  have e2 : Complex.cosh (t / 2) - Complex.sinh (t / 2) = (Real.exp (-(t / 2)) : ℂ) := by rw [Complex.cosh_sub_sinh]; push_cast; rfl
  rw [Plane.boost2, e1, e2]; rfl

theorem rr_unitary (t : ℝ) : (rr t).1 ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  have h : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rr, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

theorem rr_add (s t : ℝ) : rr (s + t) = rr s * rr t := by
  refine Subtype.ext ?_
  have c := Real.cos_add (s / 2) (t / 2)
  have d := Real.sin_add (s / 2) (t / 2)
  rw [← add_div] at c d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rr, Matrix.mul_apply, Fin.sum_univ_two, c, d, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem rr_cont : Continuous rr := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> fun_prop

/-- The space part. -/
def spc (x : E4) : Fin 3 → ℝ := fun k => x k.succ

theorem sp_spc {y : E4} (h : y 0 = 0) : sp (spc y) = y := by
  ext i; refine Fin.cases ?_ (fun k => ?_) i
  · exact h.symm
  · rfl

theorem lorentz_unitary {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) (x : E4) :
    lorentz A x 0 = x 0 ∧ spc (lorentz A x) = fun k => lorentz A (sp (spc x)) k.succ := by
  have hu : A.1 * A.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h
  have hu' : A.1ᴴ * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp h
  have tr (y : E4) : (mink y).trace = 2 * (y 0 : ℂ) := by
    rw [Plane.mink_entries, Matrix.trace_fin_two_of]; ring
  have t0 (y : E4) : lorentz A y 0 = y 0 := by
    have := congrArg Matrix.trace (mink_lorentz A y)
    rw [Matrix.trace_mul_cycle, hu', one_mul, tr, tr] at this
    exact_mod_cast mul_left_cancel₀ two_ne_zero this
  refine ⟨t0 x, ?_⟩
  have e0' : lorentz A e0 = e0 := by
    refine Lorentz.mink_inj ?_
    have : mink e0 = 1 := by
      rw [Plane.mink_entries]; ext i j; fin_cases i <;> fin_cases j <;> simp [e0]
    rw [mink_lorentz, this, mul_one, hu]
  have d : x = x 0 • e0 + sp (spc x) := by
    ext i; refine Fin.cases ?_ (fun k => ?_) i
    · simp [e0, sp]
    · simp [e0, sp, spc]
  funext k
  change lorentz A x k.succ = _
  conv_lhs => rw [d]
  rw [map_add, map_smul, e0']
  simp [e0]

theorem lorentz_aa (t : ℝ) (x : E4) : lorentz (aa t) x 0 = Real.cosh t * x 0 + Real.sinh t * x 3 ∧ lorentz (aa t) x 1 = x 1 ∧
    lorentz (aa t) x 2 = x 2 ∧ lorentz (aa t) x 3 = Real.sinh t * x 0 + Real.cosh t * x 3 := by
  let y : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![Real.cosh t * x 0 + Real.sinh t * x 3, x 1, x 2, Real.sinh t * x 0 + Real.cosh t * x 3]
  have h : lorentz (aa t) x = y := by
    refine Lorentz.mink_inj ?_
    have p : Real.exp (t / 2) * Real.exp (t / 2) = Real.cosh t + Real.sinh t := by rw [← Real.exp_add, add_halves, Real.cosh_add_sinh]
    have m : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.cosh t - Real.sinh t := by
      rw [← Real.exp_add, ← neg_add, add_halves, Real.cosh_sub_sinh]
    have o : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    have p' : (Real.exp (t / 2) : ℂ) * Real.exp (t / 2) = Real.cosh t + Real.sinh t := by exact_mod_cast p
    have m' : (Real.exp (-(t / 2)) : ℂ) * Real.exp (-(t / 2)) = Real.cosh t - Real.sinh t := by exact_mod_cast m
    have o' : (Real.exp (t / 2) : ℂ) * Real.exp (-(t / 2)) = 1 := by exact_mod_cast o
    have y0 : y 0 = Real.cosh t * x 0 + Real.sinh t * x 3 := rfl
    have y1 : y 1 = x 1 := rfl
    have y2 : y 2 = x 2 := rfl
    have y3 : y 3 = Real.sinh t * x 0 + Real.cosh t * x 3 := rfl
    rw [mink_lorentz, Plane.mink_entries, Plane.mink_entries, y0, y1, y2, y3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aa, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofReal, -Complex.ofReal_exp, -Complex.ofReal_cosh,
        -Complex.ofReal_sinh]
    · linear_combination ((x 0 : ℂ) + x 3) * p'
    · linear_combination ((x 1 : ℂ) - I * x 2) * o'
    · linear_combination ((x 1 : ℂ) + I * x 2) * o'
    · linear_combination ((x 0 : ℂ) - x 3) * m'
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The boosts along the third axis -/

/-- The Euclidean rotation in the plane `(x₀, x₃)`, as a pair. -/
def Ct (t : ℝ) : SL2 := ⟨boost 2 (t * I), boost_det 2 _⟩

def Ct' (t : ℝ) : SL2 := ⟨(boost 2 (t * I))ᵀ, by rw [Matrix.det_transpose, boost_det]⟩

theorem mem_Ct (t : ℝ) : (Ct t).1 ∈ unitaryGroup (Fin 2) ℂ := boost_unitary 2 t

theorem mem_Ct' (t : ℝ) : (Ct' t).1 ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  have := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp (boost_unitary 2 t))
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at this

theorem Ct_zero : Ct 0 = 1 ∧ Ct' 0 = 1 := by
  have h : boost 2 ((0 : ℝ) * I) = 1 := by
    rw [Plane.boost2]; ext i j; fin_cases i <;> fin_cases j <;> simp
  exact ⟨Subtype.ext h, Subtype.ext ((congrArg Matrix.transpose h).trans Matrix.transpose_one)⟩

theorem Ct_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Ct p.1).1 i j := by
  have c : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) * I / 2 := ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).div_const _
  have a := (Complex.contDiff_cosh.restrict_scalars ℝ).comp c
  have b := (Complex.contDiff_sinh.restrict_scalars ℝ).comp c
  simp only [Ct, Plane.boost2]
  fin_cases i <;> fin_cases j
  · exact a.add b
  · exact contDiff_const
  · exact contDiff_const
  · exact a.sub b

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label}

theorem turned_zero {F F' : Wd Label} (h : Turned o (Ct 0) (Ct' 0) F F') : F' = F := by
  rw [Ct_zero.1, Ct_zero.2] at h
  have u1 : (1 : SL2).1 ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup (Fin 2) ℂ).one_mem
  refine turned_unique u1 u1 h ?_
  rw [Turned, List.forall₂_same]
  refine fun p _ => ⟨by rw [show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one]; rfl, fun x x' e => ?_⟩
  rw [Plane.euc_inj' (show euc x' = euc x by simpa using e)]

/-- The word stays positive for small angles. -/
theorem near_positive (hS : OrbitSmooth Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} {Gt : ℝ → Wd Label} (pF : Positive F)
    (h : ∀ t, Turned o (Ct t) (Ct' t) F (Gt t)) : ∃ δ > 0, ∀ t : ℝ, |t| < δ → Positive (Gt t) := by
  have p0 : Positive (Gt 0) := by rw [turned_zero (h 0)]; exact pF
  have := (hS S G o ax K (fun p => Ct p.1) (fun p => Ct' p.1) (fun _ => 0) Ct_smooth (fun i j => Ct_smooth j i) contDiff_const
    (fun p => ⟨mem_Ct _, mem_Ct' _⟩) F (fun p => Gt p.1) pF
    (fun p => (h p.1).imp fun a b h => ⟨h.1, fun x x' e => by rw [add_zero]; exact h.2 x x' e⟩) (0, 0) p0).1
  have ev : ∀ᶠ t : ℝ in 𝓝 0, Positive (Gt t) :=
    ((Continuous.prodMk continuous_id continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), (0 : ℝ)) rfl).eventually this
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨δ, δ0, fun t ht => hδ (by simpa using ht)⟩

/-- A rotation along the axis `k` is a rotation along the third axis between two rotations of space. -/
theorem turned_axis {k : Fin 3} {u : SL2} (hu : u.1 ∈ unitaryGroup (Fin 2) ℂ) (hk : ∀ z : ℂ, boost k z = u.1 * boost 2 z * (u⁻¹).1) {t : ℝ} {B B' : SL2}
    (hB : B.1 = boost k (t * I) ∧ B'.1 = B.1ᵀ) {F F0 F1 F2 : Wd Label} (h0 : Turned o u⁻¹ (cj u⁻¹) F F0) (h1 : Turned o (Ct t) (Ct' t) F0 F1)
    (h : Turned o B B' F F2) : Turned o u (cj u) F1 F2 := by
  obtain ⟨iu, hu'⟩ := mem_inv hu
  obtain ⟨F', h'⟩ := exists_turned o u (cj u) hu (mem_cj hu) F1
  have m1 : (Ct t * u⁻¹).1 ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup (Fin 2) ℂ).mul_mem (mem_Ct t) hu'
  have m2 : (Ct' t * cj u⁻¹).1 ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup (Fin 2) ℂ).mul_mem (mem_Ct' t) (mem_cj hu')
  have c := turned_comp m1 m2 (turned_comp hu' (mem_cj hu') h0 h1) h'
  have e1 : u * (Ct t * u⁻¹) = B := Subtype.ext (by
    rw [hB.1, hk, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]; rfl)
  have e2 : cj u * (Ct' t * cj u⁻¹) = B' := Subtype.ext (by
    have i1 : (cj u).1 = ((u⁻¹).1)ᵀ := by rw [iu]; rfl
    have i2 : (cj u⁻¹).1 = u.1ᵀ := by
      ext i j
      change (starRingEnd ℂ) ((u⁻¹).1 i j) = u.1 j i
      rw [iu, Matrix.conjTranspose_apply]; exact Complex.conj_conj _
    rw [hB.2, hB.1, hk, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, i1, i2, Matrix.transpose_mul, Matrix.transpose_mul]
    rfl)
  have uB : B.1 ∈ unitaryGroup (Fin 2) ℂ := by rw [hB.1]; exact boost_unitary k t
  have uB' : B'.1 ∈ unitaryGroup (Fin 2) ℂ := by rw [← e2]; exact (unitaryGroup (Fin 2) ℂ).mul_mem (mem_cj hu) m2
  rw [e1, e2] at c
  rwa [← turned_unique uB uB' c h]

theorem boost_words (hS : OrbitSmooth Label) (ax : Axioms S G o) {K : Space S o} (P : Pieces K) {k : Fin 3} {u : SL2} (hu : u.1 ∈ unitaryGroup (Fin 2) ℂ)
    (hk : ∀ z : ℂ, boost k z = u.1 * boost 2 z * (u⁻¹).1) {B B' : ℝ → SL2} {F : Wd Label} {Ft : ℝ → Wd Label}
    (hB : ∀ t : ℝ, (B t).1 = boost k (t * I) ∧ (B' t).1 = (B t).1ᵀ) (pF : Positive F) (hF : ∀ t, Turned o (B t) (B' t) F (Ft t)) :
    ∃ δ > 0, ∃ w : ℂ → K.H, DifferentiableOn ℂ w {z | |z.im| < δ} ∧ (∀ t : ℝ, w t = P.R u (P.B.u t (P.R u⁻¹ (K.cls F)))) ∧
      ∀ t : ℝ, |t| < δ → Positive (Ft t) ∧ w (t * I) = K.cls (Ft t) := by
  obtain ⟨-, hu'⟩ := mem_inv hu
  obtain ⟨F0, h0⟩ := exists_turned o u⁻¹ (cj u⁻¹) hu' (mem_cj hu') F
  have p0 := turned_positive hu' h0 pF
  choose Gt hGt using fun t => exists_turned o (Ct t) (Ct' t) (mem_Ct t) (mem_Ct' t) F0
  obtain ⟨δ, δ0, small⟩ := near_positive hS ax K p0 hGt
  have hr {t : ℝ} (ht : |t| < δ) : t ∈ reach Gt := fun s hs =>
    small s (lt_of_le_of_lt (by simpa using Set.abs_sub_left_of_mem_uIcc hs) ht)
  have d := P.boosts Ct Ct' F0 Gt (fun t => ⟨rfl, rfl⟩) p0 hGt
  refine ⟨δ, δ0, fun z => P.R u (P.B.u z.re (K.cls (Gt z.im))),
    (P.R u).toContinuousLinearEquiv.differentiable.comp_differentiableOn (d.mono fun z hz => hr hz), fun t => ?_, fun t ht => ?_⟩
  · rw [P.rot _ F F0 hu' pF h0]
    simp only [Complex.ofReal_re, Complex.ofReal_im, turned_zero (hGt 0)]
  · have c := turned_axis hu hk (hB t) h0 (hGt t) (hF t)
    refine ⟨turned_positive hu c (small t ht), ?_⟩
    rw [← P.rot u _ _ hu (small t ht) c]
    simp [Flow.zero]

end Poin

open Poin Late Near WordSpaceForm

/-! ## The representation -/

theorem actsExists (hP : PiecesExist Label) (hL : PieceLaws Label) (hF : SpinFrameExists Label) (hR : RankOne) (hM : MotionFrameExists Label) (hB : BoostTranslation)
    (hA : Assemble) (hK : KAK) (hX : AxisTurn) (hS : OrbitSmooth Label) :
    ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ K : Space S o, ∃ U : PoincareRep K.H, Acts K U := by
  intro S G o ax K
  obtain ⟨P⟩ := hP S G o ax K
  have l := hL S G o ax K P
  -- the one-parameter groups of rotations and translations
  let Rf : Flow K.H :=
    { u := fun t => P.R (rr t)
      add := fun s t v => by rw [rr_add, l.R_mul _ _ (rr_unitary s) (rr_unitary t)]
      cont := fun v => (l.R_cont v).comp_continuous rr_cont rr_unitary }
  let Yf : Flow K.H :=
    { u := fun t => P.Y (Pi.single 2 t)
      add := fun s t v => by rw [Pi.single_add, l.Y_add]
      cont := fun v => (l.Y_cont v).comp (continuous_single (A := fun _ : Fin 3 => ℝ) 2) }
  obtain ⟨D, hD⟩ := hF S G o ax K P Rf fun _ => rfl
  obtain ⟨D', hD'⟩ := hM S G o ax K P Yf fun _ => rfl
  have bt := hB K.H P.B P.T Yf D' hD' fun s t v => l.T_Y s _ v
  obtain ⟨L, Lc, LR, LB⟩ := hA K.H P.R P.B l.R_mul l.R_cont l.R_diag l.R_weyl (hR K.H Rf P.B D hD)
  have Y0 (v) : P.Y 0 v = v := (P.Y 0).injective (by rw [← l.Y_add, add_zero])
  let tr (x : E4) : K.H ≃ₗᵢ[ℂ] K.H := (P.Y (spc x)).trans (P.T.u (x 0))
  have trv (x v) : tr x v = P.T.u (x 0) (P.Y (spc x) v) := rfl
  -- covariance for the generators
  let C (A : SL2) : Prop := ∀ x v, L A (tr x v) = tr (lorentz A x) (L A v)
  have Cm (A A') (h : C A) (h' : C A') : C (A * A') := fun x v => by
    rw [map_mul, mul_ap, mul_ap, h', h, Lorentz.lorentz_mul]
  have Cu (A : SL2) (u : A.1 ∈ unitaryGroup (Fin 2) ℂ) : C A := fun x v => by
    rw [LR A u, trv, trv, l.R_T A u, l.R_Y A u, (lorentz_unitary u x).1, (lorentz_unitary u x).2]
  have Cb (t : ℝ) : C (aa t) := fun x v => by
    obtain ⟨a0, a1, a2, a3⟩ := lorentz_aa t x
    let w : Fin 3 → ℝ := ![x 1, x 2, 0]
    have s1 : spc x = Pi.single 2 (x 3) + w := by
      rw [sgl]; funext k; fin_cases k <;> simp [spc, w]
    have s2 : spc (lorentz (aa t) x) = Pi.single 2 (Real.sinh t * x 0) + (Pi.single 2 (Real.cosh t * x 3) + w) := by
      rw [sgl, sgl]; funext k; fin_cases k
      · simpa [spc, w] using a1
      · simpa [spc, w] using a2
      · simpa [spc, w] using a3
    have b1 (r : ℝ) (v) := (bt t r v).1
    have b2 (r : ℝ) (v) := (bt t r v).2
    rw [LB, trv, trv, a0, s1, s2, l.Y_add, l.Y_add, l.Y_add, b1]
    change P.T.u _ (Yf.u _ (P.B.u t (Yf.u _ _))) = _
    rw [b2, l.B_Y w rfl, P.T.add]
    change P.T.u _ (P.Y _ (P.T.u _ (P.Y _ _))) = _
    rw [← l.T_Y]
  let U : PoincareRep K.H :=
    { trans := tr
      trans_add := fun x y v => by
        have e : spc (x + y) = spc x + spc y := rfl
        rw [trv, trv, trv, e, PiLp.add_apply, P.T.add, l.Y_add, l.T_Y (y 0)]
      trans_continuous := fun v => by
        have c : Continuous spc := continuous_pi fun k => by unfold spc; fun_prop
        exact cont_apply (U := fun x : E4 => P.T.u (x 0)) (fun v => (P.T.cont v).comp (by fun_prop)) ((l.Y_cont v).comp c)
      lor := L
      lor_continuous := Lc
      covariant := fun A => by
        obtain ⟨u, u', q, hu, hu', -, rfl⟩ := hK A
        exact Cm _ _ (Cm _ _ (Cu u hu) (Cb q)) (Cu u' hu') }
  refine ⟨U, fun y F F' y0 pF m => ?_, fun F Ft pF m => ?_, fun A A' F F' u e pF t => ?_, fun k A B B' F Ft hAt hBt pF hFt => ?_⟩
  · change tr y _ = _
    rw [trv, y0, P.space (spc y) F F' pF (by rwa [sp_spc y0]), Flow.zero]
  · have d := P.time F (fun t => shw (t • e0) F) pF fun t => shw_moved _ _
    have up {t : ℝ} (ht : 0 ≤ t) : t ∈ reach fun t => shw (t • e0) F := fun s hs => by
      rw [Set.uIcc_of_le ht] at hs; exact shw_positive hs.1 pF
    refine ⟨_, d.continuousOn.mono fun z hz => up hz, d.mono fun z (hz : 0 < z.im) => up hz.le, fun t => ?_, fun t ht => ?_⟩
    · have a : (t • e0 : E4) 0 = t := by simp [e0]
      have b : spc (t • e0) = 0 := by funext k; simp [spc, e0]
      have c : shw ((0 : ℝ) • e0) F = F := by
        refine (Late.moved_eq (y := (0 : ℝ) • e0) ?_).symm
        exact List.forall₂_same.mpr fun p _ => ⟨rfl, fun x => by simp⟩
      change P.T.u (t : ℂ).re _ = tr _ _
      rw [trv, a, b, Y0, Complex.ofReal_re, Complex.ofReal_im]
      exact congrArg (fun F => P.T.u t (K.cls F)) c
    · change P.T.u ((t : ℂ) * I).re (K.cls (shw (((t : ℂ) * I).im • e0) F)) = _
      rw [Late.moved_eq (m t ht)]; simp [Flow.zero]
  · obtain rfl : A' = cj A := Subtype.ext e
    change L A _ = _
    rw [LR A u, P.rot A F F' u pF t]
  · obtain ⟨u, hu, hk⟩ := hX k
    obtain ⟨δ, δ0, w, dw, wr, wi⟩ := boost_words hS ax P hu hk hBt pF hFt
    refine ⟨δ, δ0, w, dw, fun t => ?_, wi⟩
    have e : A t = u * aa t * u⁻¹ := Subtype.ext (by
      rw [hAt]
      change boost k t = _
      rw [hk, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, aa_boost])
    change _ = L (A t) _
    rw [e, map_mul, map_mul, mul_ap, mul_ap, LR u hu, LR _ (mem_inv hu).2, LB, wr]

/-- The Lorentz group leaves the empty word invariant. -/
theorem vacuumLorentz {S : Schwinger Label} {o : Ops Label} {K : Space S o} {U : PoincareRep K.H} (a : Acts K U) (A : SL2) : U.lor A (K.cls []) = K.cls [] := by
  have p : Positive (Label := Label) [] := ⟨⟨by simp, .nil⟩, by simp⟩
  refine generated (fun A => U.lor A (K.cls []) = K.cls []) (fun B u => a.spin B (cj B) [] [] u rfl p .nil) (fun k t B e => ?_)
    (fun B C h h' => by change U.lor (B * C) _ = _; rw [map_mul, mul_ap, h', h]) A
  obtain ⟨δ, δ0, u, du, ur, ui⟩ := a.boosts k (fun t => ⟨boost k t, boost_det k t⟩) (fun t => ⟨boost k (t * I), boost_det k _⟩)
    (fun t => ⟨(boost k (t * I))ᵀ, by rw [Matrix.det_transpose, boost_det]⟩) [] (fun _ => []) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) p (fun _ => .nil)
  refine ext_inner_left ℂ fun y => ?_
  have := strip_eq δ0 (f := fun z => ⟪y, u z⟫_ℂ) (g := fun _ => ⟪y, K.cls []⟫_ℂ) ((innerSL ℂ y).differentiable.comp_differentiableOn du)
    (differentiableOn_const _) (fun s hs => congrArg (fun v => ⟪y, v⟫_ℂ) (ui s hs).2) t
  rw [← this]
  change _ = ⟪y, u t⟫_ℂ
  rw [ur t]
  exact congrArg (fun B => ⟪y, U.lor B (K.cls [])⟫_ℂ) (Subtype.ext e)

/-- **`PoincareAction` from its nodes.** The vacuum and the spectrum come from nodes that are proved for `TubeContinuation`. -/
theorem poincareAction_of_nodes (hP : PiecesExist Label) (hL : PieceLaws Label) (hF : SpinFrameExists Label) (hR : RankOne) (hM : MotionFrameExists Label)
    (hB : BoostTranslation) (hA : Assemble) (hK : KAK) (hX : AxisTurn) (hS : OrbitSmooth Label) : LatticeDag.FieldNodes.PoincareAction Label := by
  intro S G o ax K
  obtain ⟨U, a⟩ := actsExists hP hL hF hR hM hB hA hK hX hS S G o ax K
  exact ⟨U, a, coneOfHalf K.H U (energyPositive S G o ax K U a), vacuumFixed S G o ax K U a, vacuumLorentz a⟩

end Recon

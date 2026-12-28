import XuGap.OddBox
import XuGap.ChargeBounds
import XuGap.TransferPatch
import XuGap.TransferKernel

/-!
# Boost estimates and centering (Xu §6 and Appendix C.2)

All transfer profiles are in undilated Euclidean momentum coordinates.
The two spin labels count spinor indices, i.e. they are twice the spins.
The open-chart argument uses polarization, avoiding any choice of phases
for Clebsch–Gordan coefficients.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff InnerProductSpace SchwartzMap ComplexConjugate FourierTransform
namespace XuGap

section Spin
open Polynomial

abbrev BoostCover.Tensor (p q : ℕ) := Fin (p+1) → Fin (q+1) → ℂ
open BoostCover

/-- Unnormalized extreme read in the affine spin frame (1,z).
Use the coefficient basis of bihomogeneous forms, including multiplicities. -/
def BoostCover.extreme (p q : ℕ) (z : ℂ) : Tensor p q :=
  fun i l => z^i.val * conj z^l.val

variable {p q : ℕ}

def BoostCover.evalPair (c : Tensor p q) (z w : ℂ) : ℂ :=
  ∑ i, ∑ l, z^i.val * w^l.val * c i l

theorem BoostCover.line_extension (c : Tensor p q) (a b u v : ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, evalPair c (a + t*u) (b + t*v) = 0) :
    ∀ t : ℂ, evalPair c (a + t*u) (b + t*v) = 0 := by
  let f : ℂ[X] := ∑ i, ∑ l, (C a + X*C u)^i.val * (C b + X*C v)^l.val * C (c i l)
  have e (t : ℂ) : f.eval t = evalPair c (a + t*u) (b + t*v) := by
    simp only [f, evalPair, eval_finset_sum, eval_mul, eval_pow, eval_add, eval_C, eval_X]
  obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hf : f = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine ((Ioo_infinite (hl.trans hr)).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (e t).trans (hsub ht)
  intro t
  rw [← e, hf, eval_zero]

theorem BoostCover.coeff_vanish {n : ℕ} (c : Fin (n+1) → ℂ)
    (h : ∀ z : ℂ, (∑ i, z^i.val * c i) = 0) (i : Fin (n+1)) : c i = 0 := by
  let f : ℂ[X] := ∑ j, C (c j) * X^j.val
  have hf : f = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (infinite_univ (α := ℂ)).mono
    intro z _
    change f.eval z = 0
    simpa only [f, eval_finset_sum, eval_mul, eval_pow, eval_C, eval_X, mul_comm] using h z
  have hh := congrArg (fun g : ℂ[X] => g.coeff i.val) hf
  simpa [f, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hh

/-- Complexify first the real displacement, then the imaginary displacement. -/
theorem BoostCover.polarization (c : Tensor p q) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ z ∈ U, evalPair c z (conj z) = 0) : ∀ i l, c i l = 0 := by
  have shift (a : ℂ) (ha : a ∈ U) (x : ℂ) : evalPair c (a+x) (conj a+x) = 0 := by
    have hc : Continuous (fun t : ℝ => a + (t : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have he := hc.continuousAt (x := 0) (ho.mem_nhds (by simpa using ha : a + (↑(0:ℝ):ℂ) ∈ U))
    simpa using line_extension c a (conj a) 1 1 (by
      filter_upwards [he] with t ht
      simpa using h _ ht) x
  obtain ⟨a,ha⟩ := hu
  have both (x y : ℂ) : evalPair c (a+x+y*Complex.I) (conj a+x+y*(-Complex.I)) = 0 := by
    apply line_extension c (a+x) (conj a+x) Complex.I (-Complex.I)
    have hc : Continuous (fun t : ℝ => a + (t : ℂ)*Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have he := hc.continuousAt (x := 0) (ho.mem_nhds (by simpa using ha :
      a + (↑(0:ℝ):ℂ)*Complex.I ∈ U))
    filter_upwards [he] with t ht
    simpa [add_right_comm] using shift _ ht x
  have allPairs (z w : ℂ) : evalPair c z w = 0 := by
    let x := (z - a + (w - conj a))/2
    let y := (z - a - (w - conj a))/(2*Complex.I)
    have ey : y*Complex.I = (z - a - (w - conj a))/2 := by
      unfold y
      field_simp [Complex.I_ne_zero]
      ring
    have hxy := both x y
    rw [mul_neg, ey, show a+x+(z-a-(w-conj a))/2 = z by unfold x; ring,
      show conj a+x+ -((z-a-(w-conj a))/2) = w by unfold x; ring] at hxy
    exact hxy
  intro i
  apply coeff_vanish
  intro w
  apply coeff_vanish (fun j => ∑ l, w^l.val * c j l) _ i
  intro z
  simpa only [Finset.mul_sum, mul_assoc, evalPair] using allPairs z w

def BoostCover.unitTensor (i : Fin (p+1)) (l : Fin (q+1)) : Tensor p q :=
  fun j m => if i = j ∧ l = m then 1 else 0

theorem BoostCover.tensor_expansion (x : Tensor p q) :
    x = ∑ i, ∑ l, x i l • unitTensor i l := by
  ext i l
  simp [Finset.sum_apply, unitTensor, ite_and]

theorem BoostCover.extreme_span {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    Submodule.span ℂ (extreme p q '' U) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let c : Tensor p q := fun i l => f (unitTensor i l)
  have rep (x : Tensor p q) : f x = ∑ i, ∑ l, x i l * c i l := by
    conv_lhs => rw [tensor_expansion x]
    simp only [map_sum, map_smul, smul_eq_mul, c]
  have hz := polarization c ho hu (by
    intro z h
    have hmem : f (extreme p q z) = 0 :=
      hker (Submodule.subset_span (mem_image_of_mem _ h))
    rw [rep] at hmem
    exact hmem)
  apply hf
  apply LinearMap.ext
  intro x
  rw [rep]
  simp [hz]

end Spin

open BoostCover

/-- Squared norm of the spinor (1,z). -/
def BoostCover.den (z : ℂ) : ℝ := 1 + z.re^2 + z.im^2

theorem BoostCover.den_pos (z : ℂ) : 0 < den z := by unfold den; positivity

def BoostCover.coord (i : Fin 4) : Momentum →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

/-- The oriented spatial component paired with the time coordinate. -/
def BoostCover.longitude (z : ℂ) : Momentum →L[ℝ] ℝ :=
  (den z)⁻¹ • ((2*z.re) • coord 1 + (2*z.im) • coord 2 +
    (1-z.re^2-z.im^2) • coord 3)

def BoostCover.nullDir (z : ℂ) : Momentum →L[ℝ] ℝ := coord 0 + longitude z

theorem BoostCover.null_apply (z : ℂ) (k : Momentum) :
    nullDir z k = k 0 + (den z)⁻¹ *
      (2*z.re * k 1 + 2*z.im * k 2 + (1-z.re^2-z.im^2) * k 3) := rfl

theorem BoostCover.null_open (k : Momentum) : IsOpen {z | nullDir z k ≠ 0} := by
  have h : Continuous (fun z => nullDir z k) := by
    simp_rw [null_apply]
    have hc : Continuous den := by unfold den; fun_prop
    have hi := hc.inv₀ (fun z => (den_pos z).ne')
    fun_prop
  exact isOpen_ne_fun h continuous_const

/-- A null covector paired against transfer is a form of bidegree
(1,1), divided by the positive spinor norm squared. -/
def BoostCover.covector (k : Momentum) : Tensor 1 1 :=
  ![![(k 0 : ℂ) + k 3, (k 1 : ℂ) + Complex.I * k 2],
    ![(k 1 : ℂ) - Complex.I * k 2, (k 0 : ℂ) - k 3]]

theorem BoostCover.null_polynomial (k : Momentum) (z : ℂ) :
    evalPair (covector k) z (conj z) = ((den z * nullDir z k : ℝ) : ℂ) := by
  have hd : den z * nullDir z k = den z * k 0 +
      (2*z.re*k 1 + 2*z.im*k 2 + (1-z.re^2-z.im^2)*k 3) := by
    rw [null_apply,mul_add,mul_inv_cancel_left₀ (den_pos z).ne']
  rw [hd]
  apply Complex.ext <;> simp [-Complex.ofReal_pow,evalPair,Fin.sum_univ_two,covector,den,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring

theorem BoostCover.null_nonempty (k : Momentum) (hk : k ≠ 0)
    {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    (U ∩ {z | nullDir z k ≠ 0}).Nonempty := by
  by_contra hem
  have h (z : ℂ) (hz : z ∈ U) : nullDir z k = 0 := by
    by_contra hne
    exact hem ⟨z,hz,hne⟩
  have hp := polarization (covector k) ho hu (by
    intro z hz
    rw [null_polynomial,h z hz,mul_zero,Complex.ofReal_zero])
  have h0 := congrArg Complex.re (hp 0 0)
  have h1 := congrArg Complex.re (hp 0 1)
  have h2 := congrArg Complex.im (hp 0 1)
  have h3 := congrArg Complex.re (hp 1 1)
  simp [covector] at h0 h1 h2 h3
  apply hk
  ext i
  fin_cases i <;> change k _ = 0 <;> linarith!

section Axes

variable {p q : ℕ} {U : Set ℂ}

theorem BoostCover.finite_span (v : Tensor p q)
    (hv : v ∈ Submodule.span ℂ (extreme p q '' U)) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ U ∧
      v ∈ Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) := by
  classical
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨{z},by simpa using hz,Submodule.subset_span (mem_image_of_mem _ (by simp))⟩
  | zero => exact ⟨∅,by simp,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S,hs,hx⟩ := hx
    obtain ⟨T,ht,hy⟩ := hy
    refine ⟨S ∪ T,by rw [Finset.coe_union]; exact union_subset hs ht,?_⟩
    rw [Finset.coe_union]
    exact Submodule.add_mem _ (Submodule.span_mono (image_mono subset_union_left) hx)
      (Submodule.span_mono (image_mono subset_union_right) hy)
  | smul a x _ hx =>
    obtain ⟨S,hs,hx⟩ := hx
    exact ⟨S,hs,Submodule.smul_mem _ a hx⟩

/-- One finite selection works simultaneously for every component. -/
theorem BoostCover.axes_span (p q : ℕ) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ U ∧
      Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) = ⊤ := by
  classical
  have hv (i : Fin (p+1)) (l : Fin (q+1)) :
      unitTensor i l ∈ Submodule.span ℂ (extreme p q '' U) := by
    rw [extreme_span ho hu]
    exact Submodule.mem_top
  choose s hs hm using fun i l => finite_span (unitTensor i l) (hv i l)
  let S := Finset.univ.biUnion (fun i => Finset.univ.biUnion (s i))
  have hi (i l) : (↑(s i l) : Set ℂ) ⊆ S := by
    exact fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,h⟩⟩
  refine ⟨S,?_,eq_top_iff.mpr ?_⟩
  · intro z hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp (show z ∈ S from hz)
    obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp h
    exact hs i l h
  · intro x _
    rw [tensor_expansion x]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.span_mono (image_mono (hi i l)) (hm i l))

def BoostCover.region (S : Finset ℂ) (c : ℝ) : Set Momentum :=
  {k | ∀ z ∈ S, c < |nullDir z k|}

theorem BoostCover.region_open (S : Finset ℂ) (c : ℝ) : IsOpen (region S c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [region]
  | @insert z S _ ih =>
    have e : region (insert z S) c = {k | c < |nullDir z k|} ∩ region S c := by
      ext k
      simp [region]
    rw [e]
    exact (isOpen_lt continuous_const (nullDir z).continuous.abs).inter ih

theorem BoostCover.margin (k : Momentum) (S : Finset ℂ) (h : ∀ z ∈ S, nullDir z k ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ k ∈ region S c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp [region]⟩
  | @insert z S _ ih =>
    have hz := abs_pos.mpr (h z (Finset.mem_insert_self _ _))
    obtain ⟨c,hc,hr⟩ := ih (fun w hw => h w (Finset.mem_insert_of_mem hw))
    refine ⟨min c (|nullDir z k|/2),lt_min hc (by positivity),?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (hr w hw)

/-- Finite angular cover with a strict positive denominator margin on
each patch. The axes work for all tensor components at once, even if
the compact set meets the light cone or contains spacelike transfers. -/
theorem BoostCover.angular_cover (p q : ℕ) (ho : IsOpen U) (hu : U.Nonempty)
    {K : Set Momentum} (hc : IsCompact K) (h0 : 0 ∉ K) :
    ∃ (J : Finset K) (S : K → Finset ℂ) (c : K → ℝ),
      (∀ i ∈ J, (↑(S i) : Set ℂ) ⊆ U ∧ 0 < c i ∧
        Submodule.span ℂ (extreme p q '' (↑(S i) : Set ℂ)) = ⊤) ∧
      K ⊆ ⋃ i ∈ J, region (S i) (c i) := by
  have atPoint (k : K) : ∃ (S : Finset ℂ) (c : ℝ),
      ((↑S : Set ℂ) ⊆ U ∧ 0 < c ∧ Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) = ⊤) ∧
      k.val ∈ region S c := by
    have hk : k.val ≠ 0 := fun e => h0 (e ▸ k.property)
    obtain ⟨S,hs,hg⟩ := axes_span p q (ho.inter (null_open k)) (null_nonempty k hk ho hu)
    obtain ⟨c,hd,hr⟩ := margin k S (fun _ hz => (hs hz).2)
    exact ⟨S,c,⟨hs.trans inter_subset_left,hd,hg⟩,hr⟩
  choose S c h using atPoint
  obtain ⟨J,hJ⟩ := hc.elim_finite_subcover (fun k => region (S k) (c k))
    (fun _ => region_open _ _) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(h ⟨x,hx⟩).2⟩)
  exact ⟨J,S,c,fun i _ => (h i).1,hJ⟩

end Axes

section Cover

abbrev BoostCover.Profile := Momentum → ℂ

/-- Smooth patch profiles of radius at most two, before rescaling. -/
structure BoostCover.Test (χ : Profile) : Prop where
  smooth : ContDiff ℝ ∞ χ
  small : tsupport χ ⊆ Metric.closedBall 0 2

theorem BoostCover.Test.compact {χ : Profile} (h : Test χ) : HasCompactSupport χ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.small

theorem BoostCover.Test.times {χ η : Profile} (h : Test χ) (hs : ContDiff ℝ ∞ η) :
    Test (fun x => χ x * η x) :=
  ⟨h.smooth.mul hs, tsupport_mul_subset_left.trans h.small⟩

/-- Peeling one bump at a time avoids dividing by a partition denominator. -/
theorem BoostCover.peel {ι : Type*} (center : ι → Momentum) (b : ∀ i, ContDiffBump (center i))
    (P : Profile → Prop) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f+g))
    (localize : ∀ i χ, Test χ → tsupport χ ⊆ Metric.closedBall (center i) (b i).rOut → P χ)
    (s : Finset ι) (χ : Profile) (ht : Test χ)
    (hc : tsupport χ ⊆ ⋃ i ∈ s, Metric.ball (center i) (b i).rIn) : P χ := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty =>
    have hz : χ = 0 := by
      ext x
      by_contra hn
      have hx : x ∈ tsupport χ := subset_closure (s := Function.support χ) hn
      simpa using hc hx
    exact hz.symm ▸ zero
  | @insert i s _ ih =>
    let η : Profile := fun x => b i x
    have hs : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp ((b i).contDiff (n := ⊤))
    have hp : P (fun x => χ x * η x) := by
      apply localize i _ (ht.times hs)
      apply tsupport_mul_subset_right.trans
      rw [← (b i).tsupport_eq]
      exact closure_mono (by intro x; simp [Function.mem_support,η])
    have hr : P (fun x => χ x * (1 - η x)) := by
      refine ih _ (ht.times (contDiff_const.sub hs)) ?_
      intro x hx
      have hm := hc (tsupport_mul_subset_left hx)
      obtain ⟨j,hj,hmj⟩ := mem_iUnion₂.mp hm
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exfalso
        obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx _ Metric.isOpen_ball hmj
        have he : η y = 1 := by
          simp [η,(b _).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
        exact hy' (by simp [he])
      · exact mem_iUnion₂.mpr ⟨j,hjs,hmj⟩
    have he : χ = (fun x => χ x * η x) + (fun x => χ x * (1 - η x)) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact add _ _ hp hr

theorem BoostCover.finite_patches (P : Profile → Prop) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f+g))
    {χ : Profile} (ht : Test χ)
    (near : ∀ k ∈ tsupport χ, ∃ U ∈ 𝓝 k, ∀ f, Test f → tsupport f ⊆ U → P f) : P χ := by
  have hb (k : tsupport χ) : ∃ b : ContDiffBump k.val,
      ∀ f, Test f → tsupport f ⊆ Metric.closedBall k.val b.rOut → P f := by
    obtain ⟨U,hu,hl⟩ := near k k.property
    obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
    exact ⟨⟨r/2,r,by positivity,by linarith⟩,fun f hf hs => hl f hf (hs.trans hrU)⟩
  choose b h using hb
  obtain ⟨s,hs⟩ := IsCompact.elim_finite_subcover ht.compact
    (fun k : tsupport χ => Metric.ball k.val (b k).rIn) (fun _ => Metric.isOpen_ball)
    (fun k hk => mem_iUnion.mpr ⟨⟨k,hk⟩,Metric.mem_ball_self (b _).rIn_pos⟩)
  exact peel (fun k : tsupport χ => k.val) b P zero add h s χ ht hs

end Cover

section Geometry

/-- Spatial frame in original coordinates. The last coordinate is the
longitude used in the supertranslation. -/
structure BoostCover.Frame (z : ℂ) where
  axis : Fin 3 → Momentum →L[ℝ] ℝ
  last : axis 2 = longitude z
  rotate : ∀ k, (axis 0 k)^2 + (axis 1 k)^2 + (axis 2 k)^2 =
    (k 1)^2 + (k 2)^2 + (k 3)^2

/-- Explicit completion of the longitude. -/
def BoostCover.frame (z : ℂ) : Frame z where
  axis := ![coord 1 - (2*z.re / den z) • (z.re • coord 1 + z.im • coord 2 + coord 3),
    coord 2 - (2*z.im / den z) • (z.re • coord 1 + z.im • coord 2 + coord 3), longitude z]
  last := rfl
  rotate k := by
    change (k 1 - 2*z.re / den z * (z.re*k 1 + z.im*k 2 + k 3))^2 +
      (k 2 - 2*z.im / den z * (z.re*k 1 + z.im*k 2 + k 3))^2 +
      ((den z)⁻¹ * (2*z.re*k 1 + 2*z.im*k 2 + (1-z.re^2-z.im^2)*k 3))^2 = _
    field_simp [(den_pos z).ne']
    unfold den
    ring

def BoostCover.energies (E : ℝ) (k : Momentum) : Prop :=
  0 ≤ k 0 ∧ k 0 ≤ E ∧ (k 1)^2 + (k 2)^2 + (k 3)^2 ≤ (k 0)^2

def BoostCover.ch (E : ℝ) := (E⁻¹ + E)/2
def BoostCover.sh (E : ℝ) := (E⁻¹ - E)/2

theorem BoostCover.coefficients {E : ℝ} (he : 0 < E) (hu : E ≤ 1) :
    0 ≤ ch E ∧ 0 ≤ sh E ∧ ch E + sh E = E⁻¹ := by
  have h : E ≤ E⁻¹ := hu.trans ((one_le_inv₀ he).mpr hu)
  exact ⟨by unfold ch; positivity,by unfold sh; linarith,by unfold ch sh; ring⟩

variable {z : ℂ} (F : Frame z) {E s : ℝ}

def BoostCover.boostedTime (E : ℝ) (k : Momentum) := ch E * k 0 + sh E * F.axis 2 k

def BoostCover.boostedSpace (E : ℝ) (k : Momentum) : Spatial :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![F.axis 0 k,F.axis 1 k,sh E * k 0 + ch E * F.axis 2 k]

theorem BoostCover.null_expansion (E : ℝ) (k : Momentum) :
    boostedTime F E k + boostedSpace F E k 2 = E⁻¹ * nullDir z k := by
  change ch E * k 0 + sh E * F.axis 2 k + (sh E * k 0 + ch E * F.axis 2 k) =
    E⁻¹ * (k 0 + longitude z k)
  rw [F.last]
  unfold ch sh
  ring

theorem BoostCover.energy_window (he : 0 < E) (hu : E ≤ 1) (k : Momentum) (hk : energies E k) :
    |boostedTime F E k| ≤ 1 := by
  obtain ⟨hc,hs,hcs⟩ := coefficients he hu
  obtain ⟨h0,h1,h2⟩ := hk
  have hl : |F.axis 2 k| ≤ E := by
    apply le_trans _ h1
    apply le_of_sq_le_sq _ h0
    rw [sq_abs]
    nlinarith [F.rotate k, sq_nonneg (F.axis 0 k),sq_nonneg (F.axis 1 k)]
  unfold boostedTime
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hs,abs_of_nonneg h0]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hc) (mul_le_mul_of_nonneg_left hl hs)).trans ?_
  rw [← add_mul,hcs,inv_mul_cancel₀ he.ne']

def BoostCover.widths (E s : ℝ) : Fin 3 → ℝ := ![2*(E*s),2*(E*s),2*s]

theorem BoostCover.widths_pos (he : 0 < E) (hs : 0 < s) (i : Fin 3) : 0 < widths E s i := by
  fin_cases i <;> simp [widths] <;> positivity

theorem BoostCover.fits (he : 0 < E) (hu : E ≤ 1) (hs : 0 < s)
    (k : Momentum) (hk : ‖(E*s)⁻¹ • k‖ ≤ 2) (i : Fin 3) :
    |boostedSpace F E k i - (0 : Spatial) i| ≤ widths E s i := by
  have hp := mul_pos he hs
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_comm] at hk
  have ha (j : Fin 3) : |F.axis j k| ≤ 2*(E*s) := by
    apply le_trans _ hk
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
    simp only [Real.norm_eq_abs,sq_abs]
    have hd := F.rotate k
    fin_cases j
    · change (F.axis 0 k)^2 ≤ _
      nlinarith [sq_nonneg (k 0),sq_nonneg (F.axis 1 k),sq_nonneg (F.axis 2 k)]
    · change (F.axis 1 k)^2 ≤ _
      nlinarith [sq_nonneg (k 0),sq_nonneg (F.axis 0 k),sq_nonneg (F.axis 2 k)]
    · change (F.axis 2 k)^2 ≤ _
      nlinarith [sq_nonneg (k 0),sq_nonneg (F.axis 0 k),sq_nonneg (F.axis 1 k)]
  have h0 : |k 0| ≤ 2*(E*s) := (PiLp.norm_apply_le k 0).trans hk
  obtain ⟨hc,ht,hct⟩ := coefficients he hu
  rw [PiLp.zero_apply,sub_zero]
  fin_cases i
  · exact ha 0
  · exact ha 1
  · change |sh E * k 0 + ch E * F.axis 2 k| ≤ 2*s
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg ht]
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 ht)
      (mul_le_mul_of_nonneg_left (ha 2) hc)).trans ?_
    rw [← add_mul, add_comm, hct]
    exact le_of_eq (by field_simp; ring)

def BoostCover.boxMask (E s : ℝ) (k : Momentum) :=
  spatialMultiplier (boxFrequency (widths E s) 0 (boostedSpace F E k))

def BoostCover.scale (χ : Profile) (τ : ℝ) : Profile := fun k => χ (τ⁻¹ • k)

theorem BoostCover.insert_box (he : 0 < E) (hu : E ≤ 1) (hs : 0 < s)
    {χ : Profile} (ht : Test χ) :
    scale χ (E*s) = scale χ (E*s) * boxMask F E s := by
  funext k
  rw [Pi.mul_apply]
  by_cases h : scale χ (E*s) k = 0
  · rw [h,zero_mul]
  have hn : (E*s)⁻¹ • k ∈ tsupport χ := subset_closure (s := Function.support χ) h
  have hk := ht.small hn
  rw [Metric.mem_closedBall,dist_zero_right] at hk
  rw [boxMask,boxFrequency_plateau (widths_pos he hs) (fits F he hu hs k hk),mul_one]

theorem BoostCover.volume_factor (he : 0 < E) (hs : 0 < s) :
    Real.sqrt (widths E s 0 * widths E s 1 * widths E s 2) =
      Real.sqrt 8 * E * s * Real.sqrt s := by
  change Real.sqrt (2*(E*s) * (2*(E*s)) * (2*s)) = _
  rw [show 2*(E*s) * (2*(E*s)) * (2*s) = 8 * (E*s)^2 * s by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]
  ring

end Geometry
section Bounds

abbrev BoostCover.Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
abbrev BoostCover.Read (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ℝ → Profile →ₗ[ℂ] Op H

def BoostCover.factor (j : ℝ) (odd : Bool) (E s : ℝ) : ℝ :=
  E^(j+1) * (if odd then s else 1) * Real.sqrt s

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {j E s : ℝ} {odd : Bool} {χ : Profile}

def BoostCover.Bound (j : ℝ) (odd : Bool) (A : Read H) (χ : Profile) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ 1 → ∀ s, 0 < s →
    ‖A E (scale χ (E*s))‖ ≤ C * factor j odd E s

theorem BoostCover.Bound.zero_profile (A : Read H) : Bound j odd A 0 :=
  ⟨0,le_rfl,fun _ _ _ _ _ => by rw [show scale 0 _ = 0 from rfl, map_zero,norm_zero,zero_mul]⟩

theorem BoostCover.Bound.zero_read (χ : Profile) : Bound j odd (0 : Read H) χ :=
  ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩

theorem BoostCover.Bound.add_profile {A : Read H} {ψ : Profile} (h : Bound j odd A χ)
    (g : Bound j odd A ψ) : Bound j odd A (χ+ψ) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := g
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  intro E he hu s hs
  rw [show scale (χ+ψ) (E*s) = scale χ (E*s) + scale ψ (E*s) from rfl, map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h E he hu s hs) (g E he hu s hs))

theorem BoostCover.Bound.add {A B : Read H} (h : Bound j odd A χ)
    (g : Bound j odd B χ) : Bound j odd (A+B) χ := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := g
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  intro E he hu s hs
  rw [Pi.add_apply,LinearMap.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h E he hu s hs) (g E he hu s hs))

theorem BoostCover.Bound.smul (a : ℂ) {A : Read H} (h : Bound j odd A χ) :
    Bound j odd (a • A) χ := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨‖a‖*C,by positivity,?_⟩
  intro E he hu s hs
  rw [Pi.smul_apply,LinearMap.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h E he hu s hs) (norm_nonneg _)

variable {z : ℂ} {F : Frame z}

theorem BoostCover.scaled_test {τ : ℝ} (hτ : 0 < τ) (ht : Test χ) :
    ContDiff ℝ ∞ (scale χ τ) ∧ HasCompactSupport (scale χ τ) := by
  refine ⟨ht.smooth.comp (contDiff_const.smul contDiff_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (τ*2))
  intro k hk
  have h := ht.small (subset_closure (s := Function.support χ)
    (show χ (τ⁻¹ • k) ≠ 0 from hk))
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hτ).le,
    inv_mul_le_iff₀ hτ] at h
  rwa [Metric.mem_closedBall,dist_zero_right]

def BoostCover.masked (F : Frame z) (E : ℝ) (b : Fin 3 → ℝ) (k : Momentum) : ℂ :=
  spatialMultiplier (boxFrequency b 0 (boostedSpace F E k))

/-- C.2 before the boost. All bounds and the short smear refer to the
single fixed band L=1. The last identity is the Fourier calculus for
products of masks in original coordinates and boosted spatial boxes.
The two outer contractions include the boosts of the external states. -/
structure BoostCover.OddInput (F : Frame z) (j : ℝ) (A : Read H) where
  R : ℝ
  M : ℝ
  N : ℝ
  C : ℝ
  band : OddBand H R M N
  D : Spatial → Op H
  cont : Continuous D
  bounded : ∀ x, ‖D x‖ ≤ C
  P : Op H
  contract : ‖P‖ ≤ 1
  u : BandFlow H 1
  v : BandFlow H 1
  f : ContDiffBump (0 : ℝ)
  short : 4*1*f.rOut ≤ 1
  smear : ∀ x, P * band.A x = ∫ t, f.normed volume t • (u.U t * D x * v.U t)
  left : ℝ → Op H
  right : ℝ → Op H
  boost : ℝ → Profile →ₗ[ℂ] Op H
  restrict : ∀ E, 0 < E → E ≤ 1 →
    (∀ k, energies E k → |boostedTime F E k| ≤ 1) →
    ‖left E‖ ≤ 1 ∧ ‖right E‖ ≤ 1 ∧ ∀ ψ : Profile,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      A E ψ = (Real.exp (-(Real.log E⁻¹ * j)) : ℂ) • (left E * boost E ψ * right E)
  orbit : ℝ → Momentum → Op H →L[ℂ] Op H
  continuous : ∀ E, 0 < E → E ≤ 1 → ∀ B, Continuous (fun x => orbit E x B)
  isometry : ∀ E, 0 < E → E ≤ 1 → ∀ x B, ‖orbit E x B‖ = ‖B‖
  calculus : ∀ E, 0 < E → E ≤ 1 → ∀ (g : 𝓢(Momentum, ℂ)) (L : Momentum →L[ℝ] Momentum)
      (b : Fin 3 → ℝ), (∀ i, 0 < b i) →
    boost E ((fun k => g (L k)) * masked F E b) =
      ∫ x, inverseKernel g x • orbit E (translateBy L x)
        (∫ y, boxKernel spatialKernel b 0 y • D y)

theorem BoostCover.op_smul_norm (c : ℂ) (V : Op H) : ‖c • V‖ = ‖c‖ * ‖V‖ := norm_smul c V

variable [CompleteSpace H]

theorem BoostCover.odd_patch {A : Read H} (a : OddInput F j A) (ht : Test χ) :
    Bound j true A χ := by
  let g := compactSchwartz ht.smooth ht.compact
  let K := ∫ x, ‖inverseKernel g x‖
  let B := 2 * oddConstant a.R a.M a.N spatialKernel
  have hk : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  have hb : 0 ≤ B := by unfold B oddConstant; positivity
  refine ⟨K * B * Real.sqrt 8,by positivity,?_⟩
  intro E he hu s hs
  let L := (E*s)⁻¹ • ContinuousLinearMap.id ℝ Momentum
  let b := widths E s
  let V := ∫ y, boxKernel spatialKernel b 0 y • a.D y
  have hp := widths_pos he hs
  have hV : ‖V‖ ≤ B * Real.sqrt (b 0 * b 1 * b 2) :=
    a.band.remove a.cont a.bounded a.P a.contract a.u a.v a.f a.short a.smear spatialKernel hp 0
  have hcost := (patch_cost g L (a.continuous E he hu V)
    (fun x => (a.isometry E he hu x V).le.trans hV)).2
  obtain ⟨hl,hr,eq⟩ := a.restrict E he hu (energy_window F he hu)
  have heq : scale χ (E*s) = (fun k => g (L k)) * masked F E b := insert_box F he hu hs ht
  obtain ⟨hd,hsupp⟩ := scaled_test (mul_pos he hs) ht
  rw [eq _ hd hsupp,op_smul_norm,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_inv,neg_mul,neg_neg,
    ← Real.rpow_def_of_pos he]
  refine (mul_le_mul_of_nonneg_left (block_norm _ _ _ hl hr) (Real.rpow_pos_of_pos he j).le).trans ?_
  rw [heq,a.calculus E he hu g L b hp]
  refine (mul_le_mul_of_nonneg_left hcost (Real.rpow_pos_of_pos he j).le).trans ?_
  change E^j * (K * (B * Real.sqrt (b 0*b 1*b 2))) ≤ _
  rw [show Real.sqrt (b 0*b 1*b 2) = _ from volume_factor he hs,
    factor, Real.rpow_add he,Real.rpow_one]
  exact le_of_eq (by simp only [ite_true]; ring)

end Bounds
section Even
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {j E s : ℝ} {χ : Profile} {z : ℂ} {F : Frame z}

def BoostCover.reciprocal (χ : Profile) (d : Momentum →L[ℝ] ℝ) : Profile :=
  fun k => χ k * (d k : ℂ)⁻¹

theorem BoostCover.reciprocal_test (ht : Test χ) (d : Momentum →L[ℝ] ℝ)
    (hn : ∀ k ∈ tsupport χ, d k ≠ 0) : Test (reciprocal χ d) :=
  ⟨patch_reciprocal ht.smooth d hn,tsupport_mul_subset_left.trans ht.small⟩

theorem BoostCover.cancel_derivative (d : Momentum →L[ℝ] ℝ)
    (hn : ∀ k ∈ tsupport χ, d k ≠ 0) {τ : ℝ} :
    (fun k => scale (reciprocal χ d) τ k * (d k : ℂ)) = (τ : ℂ) • scale χ τ := by
  funext k
  simp only [Pi.smul_apply,smul_eq_mul,scale,reciprocal]
  by_cases hz : χ (τ⁻¹ • k) = 0
  · simp [hz]
  have hne := hn _ (subset_closure (s := Function.support χ) hz)
  have h : d k ≠ 0 := by
    intro e
    exact hne (by rw [map_smul,e,smul_zero])
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,mul_inv_rev,inv_inv]
  have hn' : (d k : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp [hn']
  ring

def BoostCover.comm (Q : Op H) (U : Op H) := Q * U - U * Q

def BoostCover.anti (Q : Op H) (U : Op H) := Q * U + U * Q

theorem BoostCover.two_orders (Q B U : Op H) :
    comm (anti Q B) U = anti Q (comm B U) + anti B (comm Q U) := by
  simp only [comm,anti,add_mul,mul_add,mul_sub,sub_mul,mul_assoc]
  abel

theorem BoostCover.anti_cost (Q U : Op H) (hq : ‖Q‖ ≤ 2 * Real.sqrt E) :
    ‖anti Q U‖ ≤ 4 * Real.sqrt E * ‖U‖ := by
  have h := variation_bound Q Q U (z := -1) (by simp) hq hq
  rw [neg_smul,one_smul,sub_neg_eq_add] at h
  unfold anti
  linarith

/-- Rotated charge pair, the two inner fields and the translation law.
The weights of the inner fields are the spin weights in this frame. -/
structure BoostCover.EvenInput (F : Frame z) (j : ℝ) (A : Read H) where
  D : Submodule ℂ H
  P : ℝ → Op H
  S : Superalgebra D
  cut : EnergyCut (S.P 0) P
  generator : ℝ → Op H
  action : ∀ E (he : 0 ≤ E) (v : H),
    generator E v = (bispinor S.P 0 0 (cut.core he v) : H)
  translate : ∀ E, 0 < E → E ≤ 1 → ∀ ψ : Profile, ContDiff ℝ ∞ ψ →
    HasCompactSupport ψ → comm (generator E) (A E ψ) = A E (fun k => ψ k * (nullDir z k : ℂ))
  X : Read H
  Y : Read H
  xData : OddInput F (j+1/2) X
  yData : OddInput F (j+1/2) Y
  innerQ : ∀ E (he : 0 < E), E ≤ 1 → ∀ ψ : Profile, ContDiff ℝ ∞ ψ →
    HasCompactSupport ψ → X E ψ = comm (S.cutQ cut he.le 0) (A E ψ)
  innerBar : ∀ E (he : 0 < E), E ≤ 1 → ∀ ψ : Profile, ContDiff ℝ ∞ ψ →
    HasCompactSupport ψ → Y E ψ = comm (S.cutBar cut he.le 0) (A E ψ)

theorem BoostCover.EvenInput.orders {A : Read H} (a : EvenInput F j A)
    (he : 0 < E) (hu : E ≤ 1) (ψ : Profile) (hd : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    (2 : ℂ) • A E (fun k => ψ k * (nullDir z k : ℂ)) =
      anti (a.S.cutQ a.cut he.le 0) (a.Y E ψ) + anti (a.S.cutBar a.cut he.le 0) (a.X E ψ) := by
  have h : anti (a.S.cutQ a.cut he.le 0) (a.S.cutBar a.cut he.le 0) =
      (2 : ℂ) • a.generator E := by
    apply ContinuousLinearMap.ext
    intro v
    rw [anti,a.S.cut_mixed,ContinuousLinearMap.smul_apply,a.action E he.le]
  rw [a.innerQ E he hu ψ hd hc,a.innerBar E he hu ψ hd hc,← two_orders,h,
    ← a.translate E he hu ψ hd hc]
  simp only [comm,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem BoostCover.even_factor (j : ℝ) (he : 0 < E) (s : ℝ) :
    Real.sqrt E * factor (j+1/2) true E s = E*s * factor j false E s := by
  simp only [factor,ite_true,Bool.false_eq_true,ite_false]
  rw [show j+1/2+1 = 1/2+(j+1) by ring,Real.rpow_add he,← Real.sqrt_eq_rpow]
  calc
    _ = (Real.sqrt E)^2 * E^(j+1) * s * Real.sqrt s := by ring
    _ = _ := by rw [Real.sq_sqrt he.le]; ring

theorem BoostCover.even_patch [CompleteSpace H] {A : Read H} (a : EvenInput F j A)
    (ht : Test χ) (hn : ∀ k ∈ tsupport χ, nullDir z k ≠ 0) :
    Bound j false A χ := by
  have hd := reciprocal_test ht _ hn
  obtain ⟨C,hc,hX⟩ := odd_patch a.xData hd
  obtain ⟨D,hd',hY⟩ := odd_patch a.yData hd
  refine ⟨2*(C+D),by positivity,?_⟩
  intro E he hu s hs
  have hp := mul_pos he hs
  let ψ := scale (reciprocal χ (nullDir z)) (E*s)
  obtain ⟨h1,h2⟩ := scaled_test hp hd
  have eq := a.orders he hu ψ h1 h2
  dsimp [ψ] at eq
  rw [cancel_derivative _ hn,map_smul] at eq
  obtain ⟨hq,hb⟩ := a.S.op_norm a.cut he.le 0
  have hx := (anti_cost _ _ hb).trans (mul_le_mul_of_nonneg_left (hX E he hu s hs)
    (by positivity : 0 ≤ 4*Real.sqrt E))
  have hy := (anti_cost _ _ hq).trans (mul_le_mul_of_nonneg_left (hY E he hu s hs)
    (by positivity : 0 ≤ 4*Real.sqrt E))
  apply le_of_mul_le_mul_left _ (show 0 < 2*(E*s) by positivity)
  calc
    _ = ‖(2 : ℂ) • ((↑(E*s) : ℂ) • A E (scale χ (E*s)))‖ := by
      rw [op_smul_norm,op_smul_norm,Complex.norm_real,Real.norm_of_nonneg hp.le]
      norm_num [mul_assoc]
    _ ≤ _ := by
      rw [eq]
      refine (norm_add_le _ _).trans ((add_le_add hy hx).trans ?_)
      exact le_of_eq (by
        rw [show 4 * Real.sqrt E * (D * factor (j+1/2) true E s) +
          4 * Real.sqrt E * (C * factor (j+1/2) true E s) =
          4 * (C+D) * (Real.sqrt E * factor (j+1/2) true E s) by ring, even_factor j he]
        ring)

end Even
section Points
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : ℝ} {odd : Bool} {p q : ℕ}

def BoostCover.AxisData (z : ℂ) (j : ℝ) (odd : Bool) (A : Read H) : Prop :=
  ∃ F : Frame z, if odd then Nonempty (OddInput F j A) else Nonempty (EvenInput F j A)

theorem BoostCover.fixed_axis {z : ℂ} {A : Read H} (a : AxisData z j odd A)
    {χ : Profile} (ht : Test χ) (hn : ∀ k ∈ tsupport χ, nullDir z k ≠ 0) :
    Bound j odd A χ := by
  obtain ⟨F,h⟩ := a
  cases odd
  · exact even_patch (F := F) (Classical.choice h) ht hn
  · exact odd_patch (F := F) (Classical.choice h) ht

def BoostCover.weight (p q : ℕ) : ℝ := ((p : ℝ) + q)/2

/-- Only extreme reads enter the covariance and locality assumptions. -/
def BoostCover.PointData (odd : Bool) (A : Tensor p q →ₗ[ℂ] Read H) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, AxisData z (weight p q) odd (A (extreme p q z))

theorem BoostCover.on_region {A : Tensor p q →ₗ[ℂ] Read H}
    (S : Finset ℂ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ z ∈ S, AxisData z (weight p q) odd (A (extreme p q z)))
    (hspan : Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) = ⊤)
    (v : Tensor p q) {χ : Profile} (ht : Test χ) (hr : tsupport χ ⊆ region S c) :
    Bound (weight p q) odd (A v) χ := by
  have hv : v ∈ Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) := by
    rw [hspan]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨z,hz,rfl⟩ := h
    exact fixed_axis (ha z hz) ht (fun _ h => abs_pos.mp (hc.trans (hr h z hz)))
  | zero =>
    rw [map_zero]
    exact Bound.zero_read χ
  | add x y _ _ ih ig =>
    rw [map_add]
    exact ih.add ig
  | smul a x _ ih =>
    rw [map_smul]
    exact ih.smul a

theorem BoostCover.point_shell {A : Tensor p q →ₗ[ℂ] Read H} (a : PointData odd A)
    (v : Tensor p q) {χ : Profile} (ht : Test χ) (h0 : 0 ∉ tsupport χ) :
    Bound (weight p q) odd (A v) χ := by
  obtain ⟨U,ho,hu,ax⟩ := a
  obtain ⟨J,S,c,hg,hcov⟩ := angular_cover p q ho hu ht.compact h0
  refine finite_patches _ (Bound.zero_profile (A v)) (fun _ _ => Bound.add_profile) ht ?_
  intro k hk
  obtain ⟨i,hi,hk'⟩ := mem_iUnion₂.mp (hcov hk)
  obtain ⟨hs,hc,hspan⟩ := hg i hi
  exact ⟨region (S i) (c i),(region_open _ _).mem_nhds hk',
    fun _ ht' hr => on_region (S i) hc (fun z hz => ax z (hs hz)) hspan v ht' hr⟩

end Points

section Averaging

/-- The low pass has mass one. Translation invariance of any limiting
remainder follows from continuity in L1, with no support theorem for
distributions. -/
theorem BoostCover.shift_L1 (p : LowPass) {u : ℕ → Spacetime} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖p.f (x - u n) - p.f x‖) atTop (𝓝 0) := by
  let g := fun n x => ‖p.f (x - u n)‖ + ‖p.f x‖ - ‖p.f (x - u n) - p.f x‖
  have ht : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, ‖p.f x‖ + ‖p.f x‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖p.f x‖ + ‖p.f x‖) (fun n => ?_)
      (p.integrable.norm.add p.integrable.norm) ?_ ?_
    · exact (((p.cont.comp (continuous_id.sub continuous_const)).norm.add p.cont.norm).sub
        (((p.cont.comp (continuous_id.sub continuous_const)).sub p.cont).norm)).aestronglyMeasurable
    · intro n
      filter_upwards with x
      unfold g
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (norm_sub_le _ _))]
      linarith [norm_sub_norm_le (p.f (x - u n)) (p.f x)]
    · filter_upwards with x
      have hx : Tendsto (fun n => p.f (x - u n)) atTop (𝓝 (p.f x)) := by
        simpa using (p.cont.tendsto _).comp (tendsto_const_nhds (x := x) |>.sub hu)
      simpa [g] using ((hx.norm.add_const ‖p.f x‖).sub (hx.sub_const (p.f x)).norm)
  have e (n) : (∫ x, g n x) =
      (∫ x, ‖p.f x‖ + ‖p.f x‖) - ∫ x, ‖p.f (x - u n) - p.f x‖ := by
    have hi := p.integrable.comp_sub_right (u n)
    unfold g
    have ha : Integrable (fun x => ‖p.f (x - u n)‖ + ‖p.f x‖) := hi.norm.add p.integrable.norm
    have hb : Integrable (fun x => ‖p.f (x - u n) - p.f x‖) := (hi.sub p.integrable).norm
    rw [integral_sub ha hb,
      integral_add hi.norm p.integrable.norm,integral_add p.integrable.norm p.integrable.norm,
      integral_sub_right_eq_self (fun x => ‖p.f x‖)]
  simp_rw [e] at ht
  simpa using ht.const_sub (∫ x, ‖p.f x‖ + ‖p.f x‖)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded-energy translation action on compressed operators. -/
structure BoostCover.Motion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : Spacetime → Op H →L[ℂ] Op H
  cont : Continuous act
  add : ∀ x y V, act x (act y V) = act (x+y) V
  norm : ∀ x V, ‖act x V‖ = ‖V‖
  vectors : ∀ x u v, ∃ a b, ∀ V, ⟪u,act x V v⟫_ℂ = ⟪a,V b⟫_ℂ

def BoostCover.low (T : Motion H) (p : LowPass) (A : Op H) (R : ℝ) :=
  p.cut (fun x => T.act x A) R

variable (T : Motion H) (p : LowPass)

theorem BoostCover.low_integrable (A : Op H) (R : ℝ) :
    Integrable (fun x => p.f x • T.act (R • x) A) :=
  scaled_integrable (M := ‖A‖) p.integrable
    ((T.cont.comp (continuous_const.smul continuous_id)).clm_apply continuous_const)
    (fun _ => (T.norm _ _).le)

variable [CompleteSpace H]

theorem BoostCover.shift_cost (A : Op H) {R : ℝ} (hr : 0 < R) (y : Spacetime) :
    ‖T.act y (low T p A R) - low T p A R‖ ≤
      (∫ x, ‖p.f (x - R⁻¹ • y) - p.f x‖) * ‖A‖ := by
  let u := R⁻¹ • y
  have e : T.act y (low T p A R) = ∫ x, p.f (x-u) • T.act (R • x) A := by
    unfold low LowPass.cut
    rw [← (T.act y).integral_comp_comm (low_integrable T p A R),
      ← integral_sub_right_eq_self (fun x => T.act y (p.f x • T.act (R • x) A)) u]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul,T.add,smul_sub,show R • u = y from smul_inv_smul₀ hr.ne' y,
      add_sub_cancel]
  have hi : Integrable (fun x => p.f (x-u) • T.act (R • x) A) :=
    scaled_integrable (M := ‖A‖) (p.integrable.comp_sub_right u)
      ((T.cont.comp (continuous_const.smul continuous_id)).clm_apply continuous_const)
      (fun _ => (T.norm _ _).le)
  rw [e,low,LowPass.cut,← integral_sub hi (low_integrable T p A R)]
  simp_rw [← sub_smul]
  exact convolution_L1 volume _ ((p.integrable.comp_sub_right u).sub p.integrable)
    (fun _ => (T.norm _ _).le)

theorem BoostCover.fixed_limit (A B : Op H) {R : ℕ → ℝ} (hr : ∀ n, 0 < R n)
    (hg : Tendsto R atTop atTop) (h : Tendsto (fun n => low T p A (R n)) atTop (𝓝 B))
    (y : Spacetime) : T.act y B = B := by
  have hu : Tendsto (fun n => (R n)⁻¹ • y) atTop (𝓝 0) := by
    simpa using hg.inv_tendsto_atTop.smul_const y
  have hz : Tendsto (fun n => T.act y (low T p A (R n)) - low T p A (R n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => shift_cost T p A (hr n) y)
      (by simpa using (shift_L1 p hu).mul_const ‖A‖)
  exact sub_eq_zero.mp (tendsto_nhds_unique (((T.act y).continuous.tendsto B |>.comp h).sub h) hz)

end Averaging

section Cone
open scoped ENNReal

def BoostCover.center : Momentum := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0,1,0,0]

def BoostCover.cone : ContDiffBump center :=
  ⟨1/8,1/4,by norm_num,by norm_num⟩

def BoostCover.radius (n : ℕ) := (n : ℝ) + 1

theorem BoostCover.radius_grows : Tendsto radius atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem BoostCover.spacelike {x : Momentum} (hx : x ∈ tsupport (cone.normed volume)) :
    |x 0| + 1/2 ≤ x 1 := by
  rw [cone.tsupport_normed_eq,Metric.mem_closedBall,dist_eq_norm] at hx
  have h0 := (PiLp.norm_apply_le (x-center) 0).trans hx
  have h1 := (PiLp.norm_apply_le (x-center) 1).trans hx
  change |x 0 - 0| ≤ 1/4 at h0
  change |x 1 - 1| ≤ 1/4 at h1
  rw [sub_zero] at h0
  linarith [(abs_le.mp h1).1]

def BoostCover.coneTest : 𝓢(Momentum, ℂ) :=
  compactSchwartz (f := fun x => (cone.normed volume x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (cone.contDiff_normed (n := ⊤)))
    (cone.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp))

def BoostCover.coneFrequency : 𝓢(Momentum, ℂ) := SchwartzMap.fourierTransformCLE ℂ coneTest

/-- Spectral coordinates here are Fourier frequencies, i.e. -k/(2π). -/
theorem BoostCover.cone_phase (k : Momentum) (n : ℕ) :
    coneFrequency (radius n • k) =
      ∫ x, (cone.normed volume x : ℂ) * Complex.exp
        ((↑(2*Real.pi * -⟪radius n • x,k⟫_ℝ) : ℂ) * Complex.I) := by
  rw [coneFrequency,SchwartzMap.fourierTransformCLE_apply,Real.fourierIntegral_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_left,real_inner_smul_right,Circle.smul_def,Real.fourierChar_apply,
    smul_eq_mul,mul_comm]
  rfl

theorem BoostCover.schwartz_power (g : 𝓢(Momentum, ℂ)) (m : ℕ) (x : Momentum) :
    ‖x‖^m * ‖g x‖ ≤ SchwartzMap.seminorm ℂ m 0 g := by
  simpa only [norm_iteratedFDeriv_zero] using g.le_seminorm ℂ m 0 x

theorem BoostCover.decay (g : 𝓢(Momentum, ℂ)) {k : Momentum} (hk : k ≠ 0) :
    Tendsto (fun n => ‖g (radius n • k)‖) atTop (𝓝 0) := by
  have hg : Tendsto (fun n => ‖radius n • k‖) atTop atTop := by
    have he (n) : ‖radius n • k‖ = radius n * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by unfold radius; positivity : 0 ≤ radius n)]
    simp_rw [he]
    exact radius_grows.atTop_mul_const (norm_pos_iff.mpr hk)
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (tendsto_const_nhds (x := SchwartzMap.seminorm ℂ 1 0 g) |>.div_atTop hg)
  have hp : 0 < ‖radius n • k‖ := by
    rw [norm_smul]
    exact mul_pos (norm_pos_iff.mpr (by unfold radius; positivity)) (norm_pos_iff.mpr hk)
  rw [le_div_iff₀ hp,mul_comm]
  simpa using schwartz_power g 1 (radius n • k)

def BoostCover.mass (m : ℕ) (n : ℕ) (k : Momentum) : ℝ :=
  ((1+‖k‖^m)*‖coneFrequency (radius n • k)‖)^2

theorem BoostCover.mass_bound (m n : ℕ) (k : Momentum) :
    mass m n k ≤
      (SchwartzMap.seminorm ℂ 0 0 coneFrequency + SchwartzMap.seminorm ℂ m 0 coneFrequency)^2 := by
  have hk : ‖k‖ ≤ ‖radius n • k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by unfold radius; positivity : 0 ≤ radius n)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold radius; simp)
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,one_mul]
  refine add_le_add (coneFrequency.norm_le_seminorm ℂ _) ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hk m)
    (norm_nonneg _)).trans (schwartz_power _ _ _)

theorem BoostCover.spectral_decay (μ : Measure Momentum) [IsFiniteMeasure μ] (h0 : μ {0} = 0)
    (m : ℕ) : Tendsto (fun n => ∫ k, mass m n k ∂μ) atTop (𝓝 0) := by
  have ha : ∀ᵐ k ∂μ, k ≠ (0 : Momentum) := by
    rw [ae_iff]
    simpa using h0
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := mass m) (f := fun _ => (0 : ℝ))
    (fun _ => (SchwartzMap.seminorm ℂ 0 0 coneFrequency +
      SchwartzMap.seminorm ℂ m 0 coneFrequency)^2)
    (fun n => (show Continuous (mass m n) from by unfold mass; fun_prop).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (by unfold mass; positivity : 0 ≤ mass m n k)]
      exact mass_bound _ _ _) (by
        filter_upwards [ha] with k hk
        simpa [mass] using ((decay coneFrequency hk).const_mul (1+‖k‖^m)).pow 2)
  simpa using h

end Cone

section Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Motion H)

def BoostCover.shift (n : ℕ) (x : Momentum) : Spacetime := coordinates (radius n • x)

def BoostCover.average (n : ℕ) : Op H →L[ℂ] Op H :=
  ∫ x, cone.normed volume x • T.act (shift n x)

theorem BoostCover.bump_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Momentum → V} (hg : Continuous g) :
    Integrable (fun x => cone.normed volume x • g x) :=
  (cone.continuous_normed.smul hg).integrable_of_hasCompactSupport
    cone.hasCompactSupport_normed.smul_right

theorem BoostCover.shift_cont (n : ℕ) : Continuous (shift n) :=
  coordinates.continuous.comp (continuous_const.smul continuous_id)

theorem BoostCover.cone_integrable (n : ℕ) :
    Integrable (fun x => cone.normed volume x • T.act (shift n x)) :=
  bump_integrable (g := fun x => T.act (shift n x)) (T.cont.comp (shift_cont n))

theorem BoostCover.average_apply (n : ℕ) (A : Op H) :
    average T n A = ∫ x, cone.normed volume x • T.act (shift n x) A := by
  rw [average,ContinuousLinearMap.integral_apply (cone_integrable T n)]
  rfl

theorem BoostCover.average_bound (n : ℕ) (A : Op H) : ‖average T n A‖ ≤ ‖A‖ := by
  rw [average_apply]
  refine (norm_integral_le_of_norm_le
    ((cone.integrable_normed (μ := volume)).mul_const ‖A‖) ?_).trans_eq ?_
  · filter_upwards with x
    exact le_of_eq (by
      rw [show ‖cone.normed volume x • T.act (shift n x) A‖ = _ from
        norm_smul (cone.normed volume x) (T.act (shift n x) A),
        Real.norm_of_nonneg (cone.nonneg_normed _),T.norm])
  · rw [integral_mul_const,cone.integral_normed,one_mul]

variable [CompleteSpace H]

theorem BoostCover.average_fixed (A : Op H) (h : ∀ x, T.act x A = A) (n : ℕ) :
    average T n A = A := by
  rw [average_apply]
  simp_rw [h]
  exact cone.integral_normed_smul volume A

theorem BoostCover.map_real {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (f : V →L[ℂ] W) (r : ℝ) (v : V) :
    f (r • v) = r • f v := (f.restrictScalars ℝ).map_smul r v

theorem BoostCover.average_move (n : ℕ) (y : Spacetime) (A : Op H) :
    average T n (T.act y A) = T.act y (average T n A) := by
  have hi : Integrable (fun x => cone.normed volume x • T.act (shift n x) A) :=
    bump_integrable (g := fun x => T.act (shift n x) A)
      ((T.cont.comp (shift_cont n)).clm_apply continuous_const)
  rw [average_apply,average_apply,← (T.act y).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_real,T.add,T.add,add_comm]

def BoostCover.weakZero (U : ℕ → Op H) := ∀ u v : H, Tendsto (fun n => ⟪u,U n v⟫_ℂ) atTop (𝓝 0)

def BoostCover.entry (u v : H) : Op H →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)

theorem BoostCover.low_average (A : Op H) (p : LowPass) (R : ℝ) (h : weakZero (fun n => average T n A)) :
    weakZero (fun n => average T n (low T p A R)) := by
  intro u v
  let g := fun (n : ℕ) (x : Spacetime) =>
    p.f x * entry u v (T.act (R • x) (average T n A))
  have he (n : ℕ) : ⟪u,average T n (low T p A R) v⟫_ℂ = ∫ x, g n x := by
    change ((entry u v).comp (average T n)) (p.cut _ R) = _
    rw [LowPass.cut,← ContinuousLinearMap.integral_comp_comm _ (low_integrable T p A R)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul,ContinuousLinearMap.comp_apply,average_move]
    rfl
  simp_rw [he]
  have hl : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ _x : Spacetime, (0 : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖p.f x‖ * (‖entry u v‖ * ‖A‖)) ?_
      (p.integrable.norm.mul_const _) ?_ ?_
    · intro n
      exact (p.cont.mul ((entry u v).continuous.comp
        ((T.cont.comp (continuous_const.smul continuous_id)).clm_apply
          continuous_const))).aestronglyMeasurable
    · intro n
      filter_upwards with x
      unfold g
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (((entry u v).le_opNorm _).trans ?_) (norm_nonneg _)
      rw [T.norm]
      exact mul_le_mul_of_nonneg_left (average_bound T n A) (norm_nonneg _)
    · filter_upwards with x
      obtain ⟨a,b,hab⟩ := T.vectors (R • x) u v
      change Tendsto (fun n => p.f x * ⟪u,T.act (R • x) (average T n A) v⟫_ℂ) _ _
      simp_rw [hab]
      simpa using (h a b).const_mul (p.f x)
  simpa using hl

end Average
section Closure
/-- Approximate first in graph norm, and later in operator norm. -/
theorem BoostCover.extend_zero {X : Type*} [PseudoMetricSpace X] {D : Set X}
    (f : X → ℕ → ℂ) (C : ℝ)
    (hf : ∀ x y n, ‖f x n - f y n‖ ≤ C * dist x y)
    (hd : ∀ y ∈ D, Tendsto (f y) atTop (𝓝 0))
    {x : X} (hx : x ∈ closure D) : Tendsto (f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho : IsOpen {y | C * dist x y < ε/2} :=
    isOpen_lt (continuous_const.mul (continuous_const.dist continuous_id)) continuous_const
  obtain ⟨y,hy,hD⟩ := mem_closure_iff.mp hx _ ho (by simp; positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hd y hD) (ε/2) (by positivity)] with n hn
  refine (dist_triangle _ (f y n) _).trans_lt ?_
  rw [dist_eq_norm]
  have hd' : C * dist x y < ε/2 := hy
  linarith [hf x y n]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem BoostCover.graph_extension (U : ℕ → Op G) (K : ℝ) (hb : ∀ n, ‖U n‖ ≤ K)
    {D : Set G} (hd : Dense D)
    (hc : ∀ x ∈ D, ∀ y ∈ D, Tendsto (fun n => ⟪x,U n y⟫_ℂ) atTop (𝓝 0)) :
    weakZero U := by
  intro x y
  refine extend_zero (fun a n => ⟪a,U n y⟫_ℂ) (K * ‖y‖) ?_ ?_ (hd x)
  · intro a b n
    rw [← inner_sub_left,dist_eq_norm,mul_comm (K * ‖y‖)]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((U n).le_of_opNorm_le (hb n) y) (norm_nonneg _))
  · intro a ha
    refine extend_zero (fun b n => ⟪a,U n b⟫_ℂ) (‖a‖ * K) ?_ (hc a ha) (hd y)
    intro b c n
    rw [← inner_sub_right,← map_sub,dist_eq_norm,mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((U n).le_of_opNorm_le (hb n) _) (norm_nonneg _))

end Closure
section Zero
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Norm convergence of the low passes and weak convergence of the cone
averages together determine the limit. No interchange of limits. -/
theorem BoostCover.identify (T : Motion H) (p : LowPass) (A B : Op H) {R : ℕ → ℝ}
    (hr : ∀ n, 0 < R n) (hg : Tendsto R atTop atTop)
    (h : Tendsto (fun n => low T p A (R n)) atTop (𝓝 B))
    (ha : weakZero (fun n => average T n A)) : B = 0 := by
  have hfixed := fixed_limit T p A B hr hg h
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hb : Tendsto (fun n => entry u v (average T n B)) atTop (𝓝 0) := by
    refine extend_zero (fun X n => entry u v (average T n X)) ‖entry u v‖ ?_ ?_
      (mem_closure_of_tendsto h (Eventually.of_forall (fun n =>
        mem_range_self (f := fun m => low T p A (R m)) n)))
    · intro X Y n
      rw [← map_sub,← map_sub,dist_eq_norm]
      exact ((entry u v).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (average_bound T n _) (norm_nonneg _))
    · rintro _ ⟨m,rfl⟩
      exact low_average T A p (R m) ha u v
  simp_rw [average_fixed T B hfixed] at hb
  rw [ContinuousLinearMap.zero_apply,inner_zero_right]
  exact tendsto_nhds_unique tendsto_const_nhds hb

theorem BoostCover.remove_zero (T : Motion H) (p : LowPass) (A : Op H)
    {R : ℕ → ℝ} (hr : ∀ n, 0 < R n) (hg : Tendsto R atTop atTop)
    (ha : weakZero (fun n => average T n A))
    {r C : ℝ} (hlt : r < 1)
    (hs : ∀ n, ‖low T p A (R n) - low T p A (R (n+1))‖ ≤ C * r^n) :
    Tendsto (fun n => low T p A (R n)) atTop (𝓝 0) ∧
      ∀ n, ‖low T p A (R n)‖ ≤ C * r^n / (1-r) := by
  have hd (n) : dist (low T p A (R n)) (low T p A (R (n+1))) ≤ C * r^n := by
    rw [dist_eq_norm]
    exact hs n
  obtain ⟨B,h⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r C (f := fun n => low T p A (R n)) hlt hd)
  rw [identify T p A B hr hg h ha] at h
  exact ⟨h,fun n => by simpa using dist_le_of_le_geometric_of_tendsto r C hlt hd h n⟩

end Zero

section Graph
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def BoostCover.graphAverage (W : Spacetime → Op G) (n : ℕ) : Op G :=
  ∫ x, cone.normed volume x • W (shift n x)

/-- Uniform polynomial graph bound before any averaging. -/
theorem BoostCover.graph_bound (W : Spacetime → Op G) (K : ℝ) (h : ∀ x, ‖W x‖ ≤ K)
    (n : ℕ) : ‖graphAverage W n‖ ≤ K := by
  refine (norm_integral_le_of_norm_le
    ((cone.integrable_normed (μ := volume)).mul_const K) ?_).trans_eq ?_
  · filter_upwards with x
    rw [show ‖cone.normed volume x • W (shift n x)‖ = _ from
      norm_smul (cone.normed volume x) (W (shift n x)),
      Real.norm_of_nonneg (cone.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (h _) (cone.nonneg_normed _)
  · rw [integral_mul_const,cone.integral_normed,one_mul]

/-- A is centered. W represents its forms in a sufficiently high graph
norm. V n represents the full vacuum vector of the compact smear in
an energy norm. μ is its polynomially damped field spectral measure.
Only the spectral projection off the origin is integrated. -/
structure BoostCover.CenterData (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : Motion H) (A : Op H) (vev : ℂ) where
  W : Spacetime → Op G
  cont : Continuous W
  K : ℝ
  bounded : ∀ x, ‖W x‖ ≤ K
  lift : H → G
  compress : ∀ x u v, ⟪u,T.act x A v⟫_ℂ = ⟪lift u,W x (lift v)⟫_ℂ
  core : Set G
  dense : Dense core
  Ω : H
  proj : Op H
  unique : ∀ v, proj v = ⟪Ω,v⟫_ℂ • Ω
  V : ℕ → H
  vacuum : ∀ n, ⟪Ω,V n⟫_ℂ = vev
  μ : Measure Momentum
  finite : IsFiniteMeasure μ
  m : ℕ
  spectrum : ∀ n, ‖V n - proj (V n)‖^2 =
    ∫ k in ({0} : Set Momentum)ᶜ, mass m n k ∂μ
  locality : ∀ u ∈ core, ∀ v ∈ core, ∃ (w : H) (R : ℝ), ∀ n,
    (∀ x ∈ tsupport (cone.normed volume), |shift n x 0| + R ≤ shift n x 1) →
    ⟪u,graphAverage W n v⟫_ℂ = ⟪w,V n - vev • Ω⟫_ℂ

variable {T : Motion H} {A : Op H} {vev : ℂ}

theorem BoostCover.vacuum_limit (a : CenterData G T A vev) :
    Tendsto (fun n => a.V n - vev • a.Ω) atTop (𝓝 0) := by
  letI := a.finite
  let ν := a.μ.restrict ({0} : Set Momentum)ᶜ
  have hn : ν {0} = 0 := by simp [ν,Measure.restrict_apply]
  have h : Tendsto (fun n => ‖a.V n - vev • a.Ω‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) := a.spectrum n
    simp_rw [a.unique,a.vacuum] at he
    simp_rw [he]
    exact spectral_decay ν hn _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h

theorem BoostCover.eventually_spacelike (R : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ tsupport (cone.normed volume),
      |shift n x 0| + R ≤ shift n x 1 := by
  filter_upwards [radius_grows.eventually (eventually_ge_atTop (2*R))] with n hn x hx
  change |radius n * x 0| + R ≤ radius n * x 1
  have hp : 0 ≤ radius n := by unfold radius; positivity
  rw [abs_mul,abs_of_nonneg hp]
  linarith [mul_le_mul_of_nonneg_left (spacelike hx) hp]

theorem BoostCover.local_average (a : CenterData G T A vev) : weakZero (graphAverage a.W) := by
  refine graph_extension _ _ (graph_bound a.W a.K a.bounded) a.dense ?_
  intro u hu v hv
  obtain ⟨w,R,hw⟩ := a.locality u hu v hv
  have h : Tendsto (fun n => ⟪w,a.V n - vev • a.Ω⟫_ℂ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) (vacuum_limit a)
  apply h.congr'
  filter_upwards [eventually_spacelike R] with n hn
  exact (hw n hn).symm

theorem BoostCover.weak_center [CompleteSpace G] [CompleteSpace H] (a : CenterData G T A vev) :
    weakZero (fun n => average T n A) := by
  intro u v
  have e (n : ℕ) : ⟪u,average T n A v⟫_ℂ =
      ⟪a.lift u,graphAverage a.W n (a.lift v)⟫_ℂ := by
    rw [average_apply]
    change entry u v _ = entry (a.lift u) (a.lift v) (graphAverage a.W n)
    have hi := bump_integrable (g := fun x => T.act (shift n x) A)
      ((T.cont.comp (shift_cont n)).clm_apply continuous_const)
    have hj := bump_integrable (g := fun x => a.W (shift n x)) (a.cont.comp (shift_cont n))
    rw [graphAverage,← (entry u v).integral_comp_comm hi,
      ← (entry (a.lift u) (a.lift v)).integral_comp_comm hj]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_real,map_real]
    exact congrArg (fun t : ℂ => cone.normed volume x • t) (a.compress _ u v)
  simp_rw [e]
  exact local_average a _ _

end Graph
section Shells

def BoostCover.cutoff (R : ℝ) : Profile := fun k => multiplier (R • k)

def BoostCover.annulus : Profile := cutoff 1 - cutoff 4

theorem BoostCover.annulus_test : Test annulus ∧ 0 ∉ tsupport annulus := by
  have he (k : Momentum) : annulus k = multiplier k - multiplier ((4:ℝ) • k) := by
    simp [annulus,cutoff]
  have hs : ContDiff ℝ ∞ annulus :=
    (smooth_multiplier.comp (contDiff_const.smul contDiff_id)).sub
      (smooth_multiplier.comp (contDiff_const.smul contDiff_id))
  have h (k : Momentum) : ‖k‖ ≤ 1/4 ∨ 2 ≤ ‖k‖ → annulus k = 0 := by
    rw [he]
    have hn : ‖(4:ℝ) • k‖ = 4 * ‖k‖ := by rw [norm_smul]; norm_num
    rintro (hl | hu)
    · rw [multiplier_plateau _ (by linarith),multiplier_plateau _ (by linarith),sub_self]
    · rw [multiplier_outside _ hu,multiplier_outside _ (by linarith),sub_self]
  refine ⟨⟨hs,closure_minimal ?_ Metric.isClosed_closedBall⟩,?_⟩
  · intro k hk
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun hh => hk (h k (.inr hh.le)))
  · have hh : tsupport annulus ⊆ {k | (1:ℝ)/4 ≤ ‖k‖} := by
      refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
      exact fun k hk => le_of_not_gt (fun hl => hk (h k (.inl hl.le)))
    intro he'
    have h0 : (1:ℝ)/4 ≤ ‖(0 : Momentum)‖ := hh he'
    norm_num at h0

def BoostCover.relative (n : ℕ) : ℝ := 4 * ((1:ℝ)/2)^(2*n)

def BoostCover.ratio (odd : Bool) : ℝ := if odd then 1/8 else 1/2

def BoostCover.initialCost (odd : Bool) : ℝ := if odd then 8 else 2

theorem BoostCover.ratio_lt (odd : Bool) : ratio odd < 1 := by cases odd <;> norm_num [ratio]

theorem BoostCover.relative_pos (n : ℕ) : 0 < relative n := by unfold relative; positivity

theorem BoostCover.rescale_annulus (E : ℝ) (n : ℕ) :
    scale annulus (E*relative n) =
      cutoff (shellRadius (4*E) n) - cutoff (shellRadius (4*E) (n+1)) := by
  have he : (E*relative n)⁻¹ = shellRadius (4*E) n := by
    rw [relative,shellRadius,mul_inv_rev,mul_inv_rev,one_div,inv_pow,inv_inv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hn : shellRadius (4*E) (n+1) = 4 * shellRadius (4*E) n := by
    rw [shellRadius,shellRadius,Nat.mul_add,Nat.mul_one,pow_add]
    ring
  funext k
  simp only [scale,annulus,Pi.sub_apply,cutoff,he,hn,one_smul,smul_smul,one_mul]

theorem BoostCover.shell_factor (j E : ℝ) (odd : Bool) (n : ℕ) :
    factor j odd E (relative n) =
      initialCost odd * E^(j+1) * ratio odd ^ n := by
  have he : relative n = (2*((1:ℝ)/2)^n)^2 := by
    rw [relative,Nat.mul_comm,pow_mul,mul_pow]
    ring
  have hs : Real.sqrt (relative n) = 2*((1:ℝ)/2)^n := by
    rw [he,Real.sqrt_sq (by positivity)]
  cases odd
  · simp only [factor,hs,initialCost,ratio,Bool.false_eq_true,ite_false]
    ring
  · simp only [factor,hs,initialCost,ratio,ite_true]
    rw [he]
    rw [show (1:ℝ)/8 = (1/2:ℝ)^3 by norm_num,← pow_mul, Nat.mul_comm 3 n,pow_mul]
    ring

theorem BoostCover.band_norm {E : ℝ} {k : Momentum} (hk : energies E k) : ‖k‖ ≤ 2*E := by
  obtain ⟨hp,hu,hs⟩ := hk
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff,Fin.sum_univ_four]
  simp only [Real.norm_eq_abs,sq_abs]
  constructor
  · linarith
  · nlinarith [sq_nonneg E,pow_le_pow_left₀ hp hu 2]

theorem BoostCover.band_plateau {E : ℝ} (he : 0 < E) (k l : Momentum)
    (hk : energies E k) (hl : energies E l) : cutoff (shellRadius (4*E) 0) (k-l) = 1 := by
  apply multiplier_plateau
  have hd : ‖k-l‖ ≤ 4*E := by linarith [norm_sub_le k l,band_norm hk,band_norm hl]
  rw [norm_smul,shellRadius,Real.norm_of_nonneg (by positivity)]
  simp only [Nat.mul_zero,pow_zero,one_div]
  rwa [inv_mul_le_iff₀ (by positivity : 0 < 4*E),mul_one]

end Shells
section Conclusion

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : Read H} {E j : ℝ} {odd : Bool} {vev : ℂ}

def BoostCover.centered (A : Read H) (P : Op H) (vev : ℂ) (E : ℝ) := A E 1 - vev • P

/-- The external projection P is fixed under translations. The spectral
calculus annihilates a multiplier zero on every allowed difference.
The last field supplies local graph and vacuum data for this same block. -/
structure BoostCover.Compression (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : Read H) (E : ℝ) (P : Op H) (vev : ℂ) where
  T : Motion H
  fixed : ∀ x, T.act x P = P
  support : ∀ ψ : Profile, ContDiff ℝ ∞ ψ →
    (∀ k l, energies E k → energies E l → ψ (k-l) = 0) → A E ψ = 0
  smear : ∀ R : ℝ, A E (fun k =>
      ∫ x, unitCut.f x * Complex.exp ((↑⟪coordinates.symm (R • x), k⟫_ℝ : ℂ) * Complex.I)) =
    low T unitCut (A E 1) R
  localData : CenterData G T (centered A P vev E) vev

variable [CompleteSpace H] [CompleteSpace G] {P : Op H}

omit [CompleteSpace G] in
theorem BoostCover.low_centered (a : Compression G A E P vev) (R : ℝ) :
    low a.T unitCut (centered A P vev E) R = A E (cutoff R) - vev • P := by
  have h := a.smear R
  simp_rw [transfer_phase] at h
  change A E (cutoff R) = _ at h
  rw [h]
  unfold centered low LowPass.cut
  simp_rw [map_sub,map_smul,a.fixed,smul_sub]
  have hi : Integrable (fun x => unitCut.f x • (vev • P)) :=
    scaled_integrable (M := ‖vev • P‖) unitCut.integrable continuous_const (fun _ => le_rfl)
  rw [integral_sub (low_integrable a.T unitCut (A E 1) R) hi,integral_smul_const,
    unitCut.mass,one_smul]

omit [CompleteSpace G] in
theorem BoostCover.first_cut (a : Compression G A E P vev) (he : 0 < E) :
    low a.T unitCut (centered A P vev E) (shellRadius (4*E) 0) = centered A P vev E := by
  let R := shellRadius (4*E) 0
  have hd : ContDiff ℝ ∞ (cutoff R) := smooth_multiplier.comp (contDiff_const.smul contDiff_id)
  have h := a.support (cutoff R - 1) (hd.sub contDiff_const) (by
    intro k l hk hl
    exact sub_eq_zero.mpr (band_plateau he k l hk hl))
  rw [map_sub,sub_eq_zero] at h
  rw [low_centered,h]
  rfl

theorem BoostCover.centered_shells (a : Compression G A E P vev)
    (he : 0 < E) {C : ℝ}
    (hb : ∀ s, 0 < s → ‖A E (scale annulus (E*s))‖ ≤ C * factor j odd E s) :
    Tendsto (fun n => low a.T unitCut (centered A P vev E) (shellRadius (4*E) n))
      atTop (𝓝 0) ∧
    ∀ n, ‖low a.T unitCut (centered A P vev E) (shellRadius (4*E) n)‖ ≤
      (C * initialCost odd * E^(j+1)) * ratio odd ^ n / (1 - ratio odd) := by
  apply remove_zero _ _ _ (fun n => by unfold shellRadius; positivity)
    (radii_grow (by positivity)) (weak_center a.localData) (ratio_lt odd)
  intro n
  have h := hb (relative n) (relative_pos n)
  rw [rescale_annulus,map_sub,shell_factor] at h
  rw [low_centered,low_centered,sub_sub_sub_cancel_right]
  exact h.trans_eq (by ring)

/-- A scale-independent constant for the centered, unrestricted field,
and the actual limit of the uncentered low pass. -/
theorem BoostCover.recover (P : ℝ → Op H)
    (a : ∀ E, 0 < E → E ≤ 1 → Compression G A E (P E) vev)
    (h : Bound j odd A annulus) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ 1 →
      ‖centered A (P E) vev E‖ ≤ K * E^(j+1) ∧
      Tendsto (fun n => A E (cutoff (shellRadius (4*E) n))) atTop (𝓝 (vev • P E)) := by
  obtain ⟨C,hC,hb⟩ := h
  have hp : 0 < initialCost odd := by cases odd <;> norm_num [initialCost]
  have hr : 0 < 1 - ratio odd := sub_pos.mpr (ratio_lt odd)
  refine ⟨C * initialCost odd / (1-ratio odd),by positivity,?_⟩
  intro E he hu
  let c := a E he hu
  obtain ⟨hl,hk⟩ := centered_shells c he (hb E he hu)
  constructor
  · specialize hk 0
    rw [first_cut c he,pow_zero,mul_one] at hk
    exact hk.trans_eq (by ring)
  · simp_rw [low_centered] at hl
    simpa using hl.add_const (vev • P E)

/-- C4 for point components. Every constant is chosen before E and s.
At separated sites use odd_patch or even_patch in a frame fixing the
offsets. No spanning claim for rotated separated configurations is used. -/
theorem BoostCover.point_estimates {p q : ℕ} {B : Tensor p q →ₗ[ℂ] Read H}
    (b : PointData odd B) (v : Tensor p q) (P : ℝ → Op H)
    (a : ∀ E, 0 < E → E ≤ 1 → Compression G (B v) E (P E) vev) :
    (∀ χ, Test χ → 0 ∉ tsupport χ → Bound (weight p q) odd (B v) χ) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ 1 →
      ‖centered (B v) (P E) vev E‖ ≤ K * E^(weight p q + 1) ∧
      Tendsto (fun n => B v E (cutoff (shellRadius (4*E) n))) atTop (𝓝 (vev • P E)) := by
  exact ⟨fun _ => point_shell b v,
    recover P a (point_shell b v annulus_test.1 annulus_test.2)⟩

omit [CompleteSpace H] in
/-- One vacuum matrix element in the unit band suffices to remove
the possible scalar from an odd component. -/
theorem BoostCover.odd_vacuum (A : Op H) (Ω : H) (S : Op H)
    (hs : ∀ x y, ⟪S x,S y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hΩ : S Ω = Ω) (ha : ∀ x, S (A x) = -(A (S x))) :
    ⟪Ω,A Ω⟫_ℂ = 0 := by
  have h := hs Ω (A Ω)
  rw [ha,hΩ,inner_neg_right] at h
  have e : (2 : ℂ) * ⟪Ω,A Ω⟫_ℂ = 0 := by
    rw [two_mul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- Formula (6.1), including the uncentered conclusion for odd fields. -/
theorem BoostCover.odd_point {p q : ℕ} {B : Tensor p q →ₗ[ℂ] Read H}
    (b : PointData true B) (v : Tensor p q) (P : ℝ → Op H)
    (a : ∀ E, 0 < E → E ≤ 1 → Compression G (B v) E (P E) vev)
    (Ω : H) (S : Op H) (hs : ∀ x y, ⟪S x,S y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hΩ : S Ω = Ω) (ha : ∀ x, S (B v 1 1 x) = -(B v 1 1 (S x)))
    (hv : vev = ⟪Ω,B v 1 1 Ω⟫_ℂ) :
    (∀ χ, Test χ → 0 ∉ tsupport χ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ E, 0 < E → E ≤ 1 → ∀ s, 0 < s →
        ‖B v E (scale χ (E*s))‖ ≤ C * (E^(weight p q+1) * s * Real.sqrt s)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ 1 →
      ‖B v E 1‖ ≤ K * E^(weight p q+1) ∧
      Tendsto (fun n => B v E (cutoff (shellRadius (4*E) n))) atTop (𝓝 0) := by
  have hz := hv.trans (odd_vacuum _ Ω S hs hΩ ha)
  simpa [Bound,factor,centered,hz] using point_estimates b v P a

/-- Formula (6.2), with the vacuum term retained explicitly. -/
theorem BoostCover.even_point {p q : ℕ} {B : Tensor p q →ₗ[ℂ] Read H}
    (b : PointData false B) (v : Tensor p q) (P : ℝ → Op H)
    (a : ∀ E, 0 < E → E ≤ 1 → Compression G (B v) E (P E) vev) :
    (∀ χ, Test χ → 0 ∉ tsupport χ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ E, 0 < E → E ≤ 1 → ∀ s, 0 < s →
        ‖B v E (scale χ (E*s))‖ ≤ C * (E^(weight p q+1) * Real.sqrt s)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ 1 →
      ‖B v E 1 - vev • P E‖ ≤ K * E^(weight p q+1) ∧
      Tendsto (fun n => B v E (cutoff (shellRadius (4*E) n))) atTop (𝓝 (vev • P E)) := by
  simpa [Bound,factor,centered] using point_estimates b v P a

end Conclusion

#print axioms XuGap.BoostCover.line_extension
#print axioms XuGap.BoostCover.coeff_vanish
#print axioms XuGap.BoostCover.polarization
#print axioms XuGap.BoostCover.tensor_expansion
#print axioms XuGap.BoostCover.extreme_span
#print axioms XuGap.BoostCover.den_pos
#print axioms XuGap.BoostCover.null_apply
#print axioms XuGap.BoostCover.null_open
#print axioms XuGap.BoostCover.null_polynomial
#print axioms XuGap.BoostCover.null_nonempty
#print axioms XuGap.BoostCover.finite_span
#print axioms XuGap.BoostCover.axes_span
#print axioms XuGap.BoostCover.region_open
#print axioms XuGap.BoostCover.margin
#print axioms XuGap.BoostCover.angular_cover
#print axioms XuGap.BoostCover.Test.compact
#print axioms XuGap.BoostCover.Test.times
#print axioms XuGap.BoostCover.peel
#print axioms XuGap.BoostCover.finite_patches
#print axioms XuGap.BoostCover.coefficients
#print axioms XuGap.BoostCover.null_expansion
#print axioms XuGap.BoostCover.energy_window
#print axioms XuGap.BoostCover.widths_pos
#print axioms XuGap.BoostCover.fits
#print axioms XuGap.BoostCover.insert_box
#print axioms XuGap.BoostCover.volume_factor
#print axioms XuGap.BoostCover.Bound.zero_profile
#print axioms XuGap.BoostCover.Bound.zero_read
#print axioms XuGap.BoostCover.Bound.add_profile
#print axioms XuGap.BoostCover.Bound.add
#print axioms XuGap.BoostCover.Bound.smul
#print axioms XuGap.BoostCover.scaled_test
#print axioms XuGap.BoostCover.op_smul_norm
#print axioms XuGap.BoostCover.odd_patch
#print axioms XuGap.BoostCover.reciprocal_test
#print axioms XuGap.BoostCover.cancel_derivative
#print axioms XuGap.BoostCover.two_orders
#print axioms XuGap.BoostCover.anti_cost
#print axioms XuGap.BoostCover.EvenInput.orders
#print axioms XuGap.BoostCover.even_factor
#print axioms XuGap.BoostCover.even_patch
#print axioms XuGap.BoostCover.fixed_axis
#print axioms XuGap.BoostCover.on_region
#print axioms XuGap.BoostCover.point_shell
#print axioms XuGap.BoostCover.shift_L1
#print axioms XuGap.BoostCover.low_integrable
#print axioms XuGap.BoostCover.shift_cost
#print axioms XuGap.BoostCover.fixed_limit
#print axioms XuGap.BoostCover.radius_grows
#print axioms XuGap.BoostCover.spacelike
#print axioms XuGap.BoostCover.cone_phase
#print axioms XuGap.BoostCover.schwartz_power
#print axioms XuGap.BoostCover.decay
#print axioms XuGap.BoostCover.mass_bound
#print axioms XuGap.BoostCover.spectral_decay
#print axioms XuGap.BoostCover.bump_integrable
#print axioms XuGap.BoostCover.shift_cont
#print axioms XuGap.BoostCover.cone_integrable
#print axioms XuGap.BoostCover.average_apply
#print axioms XuGap.BoostCover.average_bound
#print axioms XuGap.BoostCover.average_fixed
#print axioms XuGap.BoostCover.map_real
#print axioms XuGap.BoostCover.average_move
#print axioms XuGap.BoostCover.low_average
#print axioms XuGap.BoostCover.extend_zero
#print axioms XuGap.BoostCover.graph_extension
#print axioms XuGap.BoostCover.identify
#print axioms XuGap.BoostCover.remove_zero
#print axioms XuGap.BoostCover.graph_bound
#print axioms XuGap.BoostCover.vacuum_limit
#print axioms XuGap.BoostCover.eventually_spacelike
#print axioms XuGap.BoostCover.local_average
#print axioms XuGap.BoostCover.weak_center
#print axioms XuGap.BoostCover.annulus_test
#print axioms XuGap.BoostCover.ratio_lt
#print axioms XuGap.BoostCover.relative_pos
#print axioms XuGap.BoostCover.rescale_annulus
#print axioms XuGap.BoostCover.shell_factor
#print axioms XuGap.BoostCover.band_norm
#print axioms XuGap.BoostCover.band_plateau
#print axioms XuGap.BoostCover.low_centered
#print axioms XuGap.BoostCover.first_cut
#print axioms XuGap.BoostCover.centered_shells
#print axioms XuGap.BoostCover.recover
#print axioms XuGap.BoostCover.point_estimates
#print axioms XuGap.BoostCover.odd_vacuum
#print axioms XuGap.BoostCover.odd_point
#print axioms XuGap.BoostCover.even_point

end XuGap

import LatticeGap.Root
import GapOfTheory
import XuGap.OriginalU11RawFluxFromActual851
import XuGap.OriginalU11RawWordWard851

/-!
# U11 applied to `Supercharges`

Upstream's `originalU11RawFluxFromActual851` extends charges given on words to the smooth vectors. Here the
words are the local vectors of a theory of ours. Open hypotheses: `WordCharges`.
Conclusion: every clause of `Charges` except `charge_lor`.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.Ward XuGap.NativeSchwartz

namespace LatticeGap.U11
variable (T : Theory)

/-- The `Base` of `WardProof.SpectrumModel` needs only the spectrum condition. -/
theorem base (h : T.U.SpectrumIn forwardCone) : Nonempty (Base T) := by
  have o1 : GoT.Stmt.SymbolBound := GoT.Proof.SymbolBound
  have JS : GoT.Stmt.JointSpectrum :=
    GoT.Proof.JointSpectrum (GoT.Proof.BorelCalculus (GoT.Proof.VectorMeasure o1)) GoT.Proof.CalculusLaws
  have ED : GoT.Stmt.EnergyDense := GoT.Proof.EnergyDense o1
  open GoT.WardProof.SpectrumModel in
  obtain ⟨K⟩ := JS T.H T.U h
  refine ⟨{ K := K, J := joint K, read := fun _ _ => rfl, measure := fun _ => rfl, smooth := ?_, trans := fun x v => ?_ }⟩
  · refine le_antisymm (fun v hv => ?_) fun v hv => rapid_of_smooth K h ED hv
    exact contDiff_infty.mpr fun n => smooth_of_rapid K h n v hv
  · rw [← K.trans]
    change K.read (fun p => XuGap.translationWave (XuGap.splitPosition x) (Ward.lowMomentum p)) v = _
    simp only [wave]

/-- Charges on words, and what is to be known about them: the Ward identities between word amplitudes. -/
structure WordCharges (a : ℝ) where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℂ V]
  /-- The vector of a word. -/
  read : V →ₗ[ℂ] T.U.smooth
  onto : T.localVectors ≤ LinearMap.range read
  p : Fin 4 → Module.End ℂ V
  q : Fin 2 → Module.End ℂ V
  qb : Fin 2 → Module.End ℂ V
  p_read : ∀ μ w, read (p μ w) = T.U.P μ (read w)
  star : ∀ α u v, ⟪(read (q α u) : T.H), (read v : T.H)⟫_ℂ = -⟪(read u : T.H), (read (qb α v) : T.H)⟫_ℂ
  mixed : ∀ α β w, read (q α (qb β w)) + read (qb β (q α w)) =
    -(a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ (read w)
  qq : ∀ α β w, read (q α (q β w)) + read (q β (q α w)) = 0
  bb : ∀ α β w, read (qb α (qb β w)) + read (qb β (qb α w)) = 0
  pq : ∀ μ α w, read (p μ (q α w)) = read (q α (p μ w))
  pb : ∀ μ α w, read (p μ (qb α w)) = read (qb α (p μ w))

attribute [instance] WordCharges.grp WordCharges.mod


variable {T}
open GoT.WardProof.SectorModel (low up pieces_le)

section
variable {a : ℝ} (ha : 0 < a) (hf : Fields T) (w : WordCharges T a) (b : Base T)

/-- `√(2/a)`. -/
def nrm (a : ℝ) : ℂ := ((√(2 / a) : ℝ) : ℂ)
include ha in
theorem nrm_sq : nrm a * nrm a * a = 2 := by
  have h : √(2 / a) * √(2 / a) * a = 2 := by
    rw [Real.mul_self_sqrt (by positivity)]; field_simp
  unfold nrm; exact_mod_cast h
theorem nrm_conj : conj (nrm a) = nrm a := conj_ofReal _
include ha in
theorem nrm_ne : nrm a ≠ 0 := by
  intro h; have := nrm_sq ha; rw [h] at this; norm_num at this

def rd : w.V →ₗ[ℂ] b.J.resolution.smooth := (LinearEquiv.ofEq _ _ b.smooth).symm.toLinearMap ∘ₗ w.read
theorem rd_val (u : w.V) : (rd w b u : T.H) = w.read u := rfl

include hf in
theorem graph : OriginalWordGraphDense851 b.J (LinearMap.range (rd w b)) := by
  intro v m
  have h (n : ℕ) : ∃ x : w.V, b.J.resolution.pieces.p m (rd w b x - v) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨y, hy, hlt⟩ := hf.cyclic (low b v) m (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨x, rfl⟩ := w.onto hy
    refine ⟨x, ?_⟩
    have e : rd w b x - v = -(v - rd w b x) := by abel
    rw [e, map_neg_eq_map]
    refine lt_of_le_of_lt (pieces_le b m _) ?_
    have e' : low b (v - rd w b x) = low b v - w.read x := Subtype.ext rfl
    rw [e']; exact hlt
  choose x hx using h
  refine ⟨fun n => ⟨rd w b (x n), x n, rfl⟩, ?_⟩
  exact squeeze_zero (fun _ => apply_nonneg _ _) (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat

include hf in
theorem dense : DenseRange fun u => (rd w b u : T.H) := by
  rw [Metric.denseRange_iff]
  intro z r hr
  obtain ⟨v, hv⟩ := Metric.mem_closure_iff.mp (b.J.resolution.dense z) (r / 2) (by positivity)
  obtain ⟨hv, hd⟩ := hv
  obtain ⟨y, hy, hlt⟩ := hf.cyclic (low b ⟨v, hv⟩) 0 (r / 2) (by positivity)
  obtain ⟨x, rfl⟩ := w.onto hy
  refine ⟨x, ?_⟩
  rw [GoT.Point.energy_zero] at hlt
  have : dist v (rd w b x : T.H) < r / 2 := by rw [dist_eq_norm]; exact hlt
  linarith [dist_triangle z v (rd w b x : T.H)]

theorem axis (t : ℝ) : XuGap.splitPosition (t • EuclideanSpace.single 0 1) = t • XuGap.coordinateAxis 0 := by
  refine Prod.ext (by simp [XuGap.splitPosition, XuGap.coordinateAxis]) ?_
  ext i; simp [XuGap.splitPosition, XuGap.coordinateAxis]

theorem rd_ext {x y : T.U.smooth} (h : x = y) : (LinearEquiv.ofEq _ _ b.smooth).symm x = (LinearEquiv.ofEq _ _ b.smooth).symm y := by
  rw [h]

include ha in
theorem mix_word (i j : Fin 2) (x : w.V) :
    rd w b ((nrm a • w.q i) ((-(nrm a • w.qb j)) x) + (-(nrm a • w.qb j)) ((nrm a • w.q i) x)) =
      (2 : ℂ) • rd w b (originalRawWordBispinor851 w.p i j x) := by
  have m := w.mixed i j x
  have e : (nrm a • w.q i) ((-(nrm a • w.qb j)) x) + (-(nrm a • w.qb j)) ((nrm a • w.q i) x) =
      (-(nrm a * nrm a)) • (w.q i (w.qb j x) + w.qb j (w.q i x)) := by
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, map_neg, map_smul]; module
  have k : w.read (originalRawWordBispinor851 w.p i j x) = ∑ μ, pauli μ i j • T.U.P μ (w.read x) := by
    simp only [← w.p_read]
    fin_cases i <;> fin_cases j <;>
      simp [originalRawWordBispinor851, pauli, Fin.sum_univ_four, sub_eq_add_neg]
  rw [e, map_smul]
  have m' : w.read (w.q i (w.qb j x) + w.qb j (w.q i x)) = -(a : ℂ) • w.read (originalRawWordBispinor851 w.p i j x) := by
    rw [map_add, m, k]
  have n := nrm_sq ha
  apply Subtype.ext
  change (-(nrm a * nrm a)) • (w.read _ : T.H) = (2 : ℂ) • (w.read _ : T.H)
  rw [m', Submodule.coe_smul, smul_smul, neg_mul_neg, n]

/-- The word maps in upstream's normalization `{Q, Q*} = 2 P·σ`. -/
def flux : OriginalU11RawFlux851 (V := w.V) b.J :=
  originalU11RawFluxFromActual851 b.J (rd w b) w.p (fun α => nrm a • w.q α) (fun α => -(nrm a • w.qb α))
    (graph hf w b) (dense hf w b)
    (by
      intro u v
      have d := (hasDerivAt_const (0 : ℝ) (w.read u : T.H)).inner ℂ
        (GoT.WardLib.ModelAlgebra.low_deriv 0 (w.read v))
      have k : (fun t : ℝ => ⟪(rd w b u : T.H), b.J.U (t • XuGap.coordinateAxis 0) (rd w b v)⟫_ℂ) =
          fun t : ℝ => ⟪(w.read u : T.H), T.U.trans (t • EuclideanSpace.single 0 1) (w.read v : T.H)⟫_ℂ := by
        funext t
        rw [← b.trans, ← axis]; rfl
      rw [k]
      simp only [inner_zero_left, add_zero, inner_smul_right] at d
      convert d using 3
      rw [rd_val, w.p_read]; rfl)
    (by
      intro j u v
      rw [rd_val, rd_val, rd_val, rd_val, w.p_read, w.p_read]
      exact (GoT.Energy.P_symm T.U j _ _).symm)
    (by
      intro i u v
      simp only [LinearMap.smul_apply, LinearMap.neg_apply, map_neg, map_smul, Submodule.coe_smul, Submodule.coe_neg,
        inner_smul_left, inner_neg_right, inner_smul_right, nrm_conj]
      rw [rd_val, rd_val, rd_val, rd_val, w.star]; ring)
    (mix_word ha w b)
    (by
      intro i j x
      have h := w.qq i j x
      have e : (nrm a • w.q i) ((nrm a • w.q j) x) + (nrm a • w.q j) ((nrm a • w.q i) x) =
        (nrm a * nrm a) • (w.q i (w.q j x) + w.q j (w.q i x)) := by
        simp only [LinearMap.smul_apply, map_smul]; module
      rw [e, map_smul]
      have : rd w b (w.q i (w.q j x) + w.q j (w.q i x)) = 0 := Subtype.ext (by
        rw [rd_val, map_add, h]; rfl)
      rw [this, smul_zero])
    (by
      intro i j x
      have h := w.bb i j x
      have e : (-(nrm a • w.qb i)) ((-(nrm a • w.qb j)) x) + (-(nrm a • w.qb j)) ((-(nrm a • w.qb i)) x) =
        (nrm a * nrm a) • (w.qb i (w.qb j x) + w.qb j (w.qb i x)) := by
        simp only [LinearMap.smul_apply, LinearMap.neg_apply, map_neg, map_smul]; module
      rw [e, map_smul]
      have : rd w b (w.qb i (w.qb j x) + w.qb j (w.qb i x)) = 0 := Subtype.ext (by
        rw [rd_val, map_add, h]; rfl)
      rw [this, smul_zero])
    (by
      intro j i x
      apply Subtype.ext
      simp only [LinearMap.smul_apply, map_smul, Submodule.coe_smul]
      rw [rd_val, rd_val, w.pq])
    (by
      intro j i x
      apply Subtype.ext
      simp only [LinearMap.smul_apply, LinearMap.neg_apply, map_neg, map_smul, Submodule.coe_smul, Submodule.coe_neg]
      rw [rd_val, rd_val, w.pb])

/-- Upstream's extended charges, on our smooth vectors and in our normalization. -/
def Qx (α : Fin 2) : Module.End ℂ T.U.smooth :=
  (nrm a)⁻¹ • (GoT.WardLib.MultipletMaps.tr b).symm (originalRawQ851 b.J (flux ha hf w b) α)
def Qbx (α : Fin 2) : Module.End ℂ T.U.smooth :=
  (-(nrm a)⁻¹) • (GoT.WardLib.MultipletMaps.tr b).symm (originalRawBar851 b.J (flux ha hf w b) α)

theorem Q_word (α x) : Qx ha hf w b α (w.read x) = w.read (w.q α x) := by
  have h := originalRawQ_read851 b.J (flux ha hf w b) α x
  have k : (GoT.WardLib.MultipletMaps.tr b).symm (originalRawQ851 b.J (flux ha hf w b) α) (w.read x) =
      nrm a • w.read (w.q α x) := by
    apply Subtype.ext
    have := congrArg Subtype.val h
    refine Eq.trans this ?_
    change ((rd w b ((nrm a • w.q α) x)) : T.H) = _
    rw [LinearMap.smul_apply, map_smul]; rfl
  rw [Qx, LinearMap.smul_apply, k, smul_smul, inv_mul_cancel₀ (nrm_ne ha), one_smul]

theorem Qb_word (α x) : Qbx ha hf w b α (w.read x) = w.read (w.qb α x) := by
  have h := originalRawBar_read851 b.J (flux ha hf w b) α x
  have k : (GoT.WardLib.MultipletMaps.tr b).symm (originalRawBar851 b.J (flux ha hf w b) α) (w.read x) =
      -(nrm a • w.read (w.qb α x)) := by
    apply Subtype.ext
    have := congrArg Subtype.val h
    refine Eq.trans this ?_
    change ((rd w b ((-(nrm a • w.qb α)) x)) : T.H) = _
    rw [LinearMap.neg_apply, LinearMap.smul_apply, map_neg, map_smul]; rfl
  rw [Qbx, LinearMap.smul_apply, k, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ (nrm_ne ha)]
  simp

/-! ## The algebra on smooth vectors -/

theorem Q_val (α) (v : T.U.smooth) (u : b.J.resolution.smooth) (e : (u : T.H) = v) :
    (originalRawQ851 b.J (flux ha hf w b) α u : T.H) = nrm a • (Qx ha hf w b α v : T.H) := by
  obtain rfl : u = (LinearEquiv.ofEq _ _ b.smooth).symm v := Subtype.ext e
  change _ = nrm a • (nrm a)⁻¹ • ((GoT.WardLib.MultipletMaps.tr b).symm (originalRawQ851 b.J (flux ha hf w b) α) v : T.H)
  rw [smul_smul, mul_inv_cancel₀ (nrm_ne ha), one_smul]; rfl
theorem Qb_val (α) (v : T.U.smooth) (u : b.J.resolution.smooth) (e : (u : T.H) = v) :
    (originalRawBar851 b.J (flux ha hf w b) α u : T.H) = -(nrm a • (Qbx ha hf w b α v : T.H)) := by
  obtain rfl : u = (LinearEquiv.ofEq _ _ b.smooth).symm v := Subtype.ext e
  change _ = -(nrm a • (-(nrm a)⁻¹) • ((GoT.WardLib.MultipletMaps.tr b).symm (originalRawBar851 b.J (flux ha hf w b) α) v : T.H))
  rw [smul_smul, mul_neg, mul_inv_cancel₀ (nrm_ne ha), neg_one_smul, neg_neg]; rfl

/-- Upstream's extended momentum is the generator of our translations. -/
theorem P_val (μ) (v : T.U.smooth) (u : b.J.resolution.smooth) (e : (u : T.H) = v) :
    (originalRawP851 b.J (flux ha hf w b) μ u : T.H) = T.U.P μ v := by
  have R := ((flux ha hf w b).wordFlux b.J).pReg μ
  have s := originalGraphDense_adjoint851 b.J (flux ha hf w b).graphDense R R (by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    have h1 := originalRawP_read851 b.J (flux ha hf w b) μ x
    have h2 := originalRawP_read851 b.J (flux ha hf w b) μ y
    change ⟪(originalRawP851 b.J (flux ha hf w b) μ ((flux ha hf w b).read x) : T.H), _⟫_ℂ =
      ⟪_, (originalRawP851 b.J (flux ha hf w b) μ ((flux ha hf w b).read y) : T.H)⟫_ℂ
    rw [h1, h2]; exact (flux ha hf w b).pAdj μ x y)
  have d := dense hf w b
  refine ext_inner_left ℂ fun z => congrFun (d.equalizer (g := fun z => ⟪z, _⟫_ℂ) (h := fun z => ⟪z, _⟫_ℂ)
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) (funext fun x => ?_)) z
  have h1 := originalRawP_read851 b.J (flux ha hf w b) μ x
  have h3 := s (rd w b x) u
  change ⟪(originalRawP851 b.J (flux ha hf w b) μ ((flux ha hf w b).read x) : T.H), _⟫_ℂ = _ at h3
  rw [h1] at h3
  refine h3.symm.trans ?_
  change ⟪(w.read (w.p μ x) : T.H), (u : T.H)⟫_ℂ = ⟪(w.read x : T.H), _⟫_ℂ
  rw [w.p_read, e, GoT.Energy.P_symm]

/-- **U11 for `Supercharges`.** Charges on words give operators on the smooth vectors with every
clause of `Charges` except the spin (`charge_lor`) and the action on fields (`variation`). -/
theorem charges : 
    (∀ α (v z : T.U.smooth), ⟪(z : T.H), (Qbx ha hf w b α v : T.H)⟫_ℂ = -⟪(Qx ha hf w b α z : T.H), (v : T.H)⟫_ℂ) ∧
    (∀ α, Qx ha hf w b α T.Ω = 0 ∧ Qbx ha hf w b α T.Ω = 0) ∧
    (∀ α β, Qx ha hf w b α * Qx ha hf w b β + Qx ha hf w b β * Qx ha hf w b α = 0) ∧
    (∀ α β, Qx ha hf w b α * Qbx ha hf w b β + Qbx ha hf w b β * Qx ha hf w b α =
      -(a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ) := by
  let G := ((flux ha hf w b).wordFlux b.J).superalgebra b.J
  let i : T.U.smooth ≃ₗ[ℂ] b.J.resolution.smooth := (LinearEquiv.ofEq _ _ b.smooth).symm
  have iQ (α v) : G.Q α (i v) = nrm a • i (Qx ha hf w b α v) := Subtype.ext (Q_val ha hf w b α v (i v) rfl)
  have iB (α v) : G.bar α (i v) = -(nrm a • i (Qbx ha hf w b α v)) := Subtype.ext (Qb_val ha hf w b α v (i v) rfl)
  have iP (μ v) : G.P μ (i v) = i (T.U.P μ v) := Subtype.ext (P_val ha hf w b μ v (i v) rfl)
  have n0 := nrm_ne ha
  refine ⟨fun α v z => ?_, fun α => ?_, fun α β => LinearMap.ext fun v => ?_, fun α β => LinearMap.ext fun v => ?_⟩
  · have h := G.adj α (i z) (i v)
    rw [iQ, iB] at h
    simp only [Submodule.coe_smul, Submodule.coe_neg, inner_smul_left, inner_neg_right, inner_smul_right, nrm_conj] at h
    change nrm a * ⟪(Qx ha hf w b α z : T.H), (v : T.H)⟫_ℂ = -(nrm a * ⟪(z : T.H), (Qbx ha hf w b α v : T.H)⟫_ℂ) at h
    have h' : nrm a * (⟪(z : T.H), (Qbx ha hf w b α v : T.H)⟫_ℂ + ⟪(Qx ha hf w b α z : T.H), (v : T.H)⟫_ℂ) = 0 := by
      linear_combination h
    linear_combination (mul_eq_zero.mp h').resolve_left n0
  · have p0 : T.U.P 0 T.Ω = 0 := by
      apply Subtype.ext
      change _ • fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 _ = 0
      simp [hf.vacuum_trans]
    have h := G.vacuum (i T.Ω) (by rw [iP, p0, map_zero]) α
    rw [iQ, iB, neg_eq_zero] at h
    have k {x : T.U.smooth} (e : nrm a • i x = 0) : x = 0 :=
      i.map_eq_zero_iff.mp ((smul_eq_zero.mp e).resolve_left n0)
    exact ⟨k h.1, k h.2⟩
  · have h := LinearMap.congr_fun (G.qq α β) (i v)
    simp only [LinearMap.add_apply, Module.End.mul_apply, iQ, map_smul, LinearMap.zero_apply] at h ⊢
    have h' : (nrm a * nrm a) • i (Qx ha hf w b α (Qx ha hf w b β v) + Qx ha hf w b β (Qx ha hf w b α v)) = 0 := by
      rw [map_add, ← h]; module
    exact i.map_eq_zero_iff.mp ((smul_eq_zero.mp h').resolve_left (mul_ne_zero n0 n0))
  · have h := LinearMap.congr_fun (G.mixed α β) (i v)
    have r : (XuGap.bispinor G.P α β) (i v) = i ((∑ μ, pauli μ α β • T.U.P μ) v) := by
      fin_cases α <;> fin_cases β <;>
        simp [XuGap.bispinor, pauli, Fin.sum_univ_four, sub_eq_add_neg, iP]
    simp only [LinearMap.add_apply, Module.End.mul_apply, iQ, iB, map_smul, map_neg, LinearMap.smul_apply] at h ⊢
    rw [r] at h
    have n := nrm_sq ha
    have h' : (-(nrm a * nrm a)) • i (Qx ha hf w b α (Qbx ha hf w b β v) + Qbx ha hf w b β (Qx ha hf w b α v)) =
        (2 : ℂ) • i ((∑ μ, pauli μ α β • T.U.P μ) v) := by
      rw [map_add, ← h]; module
    apply i.injective
    have m0 : -(nrm a * nrm a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero n0 n0)
    refine smul_right_injective _ m0 ?_
    refine h'.trans ?_
    change _ = -(nrm a * nrm a) • i (-(a : ℂ) • _)
    rw [map_smul, smul_smul, neg_mul_neg, n]

end

end LatticeGap.U11


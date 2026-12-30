import Recon.Proof.FrameTools

/-! # Tools for the two frames: closed spans, and the continuation along a flow -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon
namespace Fr

open Poin Rig Near

/-! ## The closed span -/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed span of a set of generators. -/
def Dc (X : Set (Fin 4 → H)) : Submodule ℂ (Fin 4 → H) := (Submodule.span ℂ X).topologicalClosure

theorem Dc_closed (X : Set (Fin 4 → H)) : IsClosed (Dc X : Set (Fin 4 → H)) := Submodule.isClosed_topologicalClosure _

theorem Dc_gen {X : Set (Fin 4 → H)} {p : Fin 4 → H} (h : p ∈ X) : p ∈ Dc X := Submodule.le_topologicalClosure _ (Submodule.subset_span h)

/-- A closed subspace with the generators contains all. -/
theorem Dc_le {X : Set (Fin 4 → H)} {E : Submodule ℂ (Fin 4 → H)} (hE : IsClosed (E : Set (Fin 4 → H))) (h : ∀ p ∈ X, p ∈ E) : Dc X ≤ E :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h) hE

/-- A continuous linear map that keeps the generators in the closed span. -/
theorem Dc_map {X : Set (Fin 4 → H)} (L : (Fin 4 → H) →L[ℂ] (Fin 4 → H)) (h : ∀ p ∈ X, L p ∈ Dc X) : ∀ p ∈ Dc X, L p ∈ Dc X :=
  Dc_le (E := (Dc X).comap L.toLinearMap) ((Dc_closed X).preimage L.continuous) h

/-- An operator applied to the components after a matrix. -/
def mix (U : H ≃ₗᵢ[ℂ] H) (k : Fin 4 → Fin 4 → ℂ) : (Fin 4 → H) →L[ℂ] (Fin 4 → H) :=
  ContinuousLinearMap.pi fun i => (U.toContinuousLinearEquiv : H →L[ℂ] H).comp
    (∑ j, k i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => H) j)

theorem mix_apply (U : H ≃ₗᵢ[ℂ] H) (k : Fin 4 → Fin 4 → ℂ) (p : Fin 4 → H) (i : Fin 4) : mix U k p i = U (∑ j, k i j • p j) := by
  simp [mix, ContinuousLinearMap.sum_apply]

/-- The derivatives along a flow pass from the generators to the closed span. -/
theorem Dc_der [CompleteSpace H] (hG : GraphClosed) {X : Set (Fin 4 → H)} (U : Flow H) (i : Fin 4)
    (h : ∀ p ∈ X, HasDerivAt (fun t => U.u t (p 0)) (p i) 0) : ∀ p ∈ Dc X, HasDerivAt (fun t => U.u t (p 0)) (p i) 0 := by
  let E : Submodule ℂ (Fin 4 → H) :=
    { carrier := {p | HasDerivAt (fun t => U.u t (p 0)) (p i) 0}
      add_mem' := fun {p q} hp hq => by
        have := HasDerivAt.add hp hq
        exact this.congr_of_eventuallyEq (.of_forall fun t => map_add (U.u t) _ _)
      zero_mem' := by
        refine (hasDerivAt_const (0 : ℝ) (0 : H)).congr_of_eventuallyEq (.of_forall fun t => map_zero (U.u t))
      smul_mem' := fun c p hp => by
        have := HasDerivAt.const_smul c (show HasDerivAt (fun t => U.u t (p 0)) (p i) 0 from hp)
        exact this.congr_of_eventuallyEq (.of_forall fun t => map_smul (U.u t) _ _) }
  have c : IsClosed (E : Set (Fin 4 → H)) := (hG H U).preimage (f := fun p : Fin 4 → H => (p 0, p i)) (by fun_prop)
  exact fun p hp => Dc_le c h hp

/-- `-i d/ds` of the family at imaginary parameters is the derivative along the flow. -/
theorem flow_rule (U : Flow H) {v : ℝ → H} {δ : ℝ} (δ0 : 0 < δ) (h : DifferentiableOn ℂ (fun z : ℂ => U.u z.re (v z.im)) {z | |z.im| < δ}) {d : H}
    (hd : HasDerivAt v d 0) : HasDerivAt (fun t => U.u t (v 0)) (-I • d) 0 := by
  have o : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have e := (h.differentiableAt (o.mem_nhds (show (0 : ℂ) ∈ _ by simpa using δ0))).hasDerivAt
  set D := deriv (fun z : ℂ => U.u z.re (v z.im)) 0
  have re : HasDerivAt (fun t : ℝ => U.u t (v 0)) D 0 := by
    have := HasDerivAt.scomp_of_eq (h := fun t : ℝ => (t : ℂ)) (0 : ℝ) e Complex.ofRealCLM.hasDerivAt (by simp)
    simpa [Function.comp_def] using this
  have im : HasDerivAt v (I • D) 0 := by
    have k : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
    have := HasDerivAt.scomp_of_eq (0 : ℝ) e k (by simp)
    simpa [Function.comp_def, FD.zero] using this
  rw [hd.unique im, smul_smul]
  simpa using re

end

/-! ## Continuation along a flow -/

variable {S : Schwinger} {G : Points} {o : Ops}

/-- The flow `U` continues the motions `g s`: a small strip for each positive word and three curves. -/
def Str (K : Space S o) (U : Flow K.H) (g : ℝ → Mo) : Prop :=
  ∀ F, Positive F → ∀ c : Crv, ∃ δ > (0 : ℝ), (∀ s : ℝ, |s| < δ → Positive (mv o (g s) F)) ∧
    DifferentiableOn ℂ (fun z : ℂ => U.u z.re (K.cls (mv o (g z.im) F))) {z | |z.im| < δ} ∧
    DifferentiableOn ℂ (fun z : ℂ => U.u z.re (Tan K F (g z.im) c)) {z | |z.im| < δ}

/-- The rotation in the plane `(x₀, x₃)`. -/
def gB (s : ℝ) : Mo := ⟨Ct s, Ct' s, 0, mem_Ct s, mem_Ct' s⟩

/-- The translation. -/
def gT (y : E4) : Mo := ⟨1, 1, y, one_mem, one_mem⟩

theorem mv_gB (s : ℝ) (F : Wd) : Turned o (Ct s) (Ct' s) F (mv o (gB s) F) := to_turned (mv_spec (gB s) F)

theorem mv_gT (y : E4) (F : Wd) : Moved y F (mv o (gT y) F) := to_moved (o := o) (mv_spec (gT y) F)

theorem gB_zero (F : Wd) : mv o (gB 0) F = F := mv_one Ct_zero.1 Ct_zero.2 rfl F

theorem gT_zero (F : Wd) : mv o (gT 0) F = F := mv_one rfl rfl rfl F

theorem small_reach {Ft : ℝ → Wd} {δ : ℝ} (h : ∀ s : ℝ, |s| < δ → Positive (Ft s)) {t : ℝ} (ht : |t| < δ) : t ∈ reach Ft := fun s hs =>
  h s (lt_of_le_of_lt (by simpa using Set.abs_sub_left_of_mem_uIcc hs) ht)

theorem strB (hD : StripDer) (ax : Axioms S G o) (K : Space S o) (P : Pieces K) : Str K P.B gB := by
  intro F pF c
  obtain ⟨δ, δ0, p, d⟩ := (hD S G o ax K P F pF (fun t => (c.m t).A) (fun t => (c.m t).B) (fun t => (c.m t).y) (fun t => mv o (c.m t) F)
    c.sA c.sB c.sy
    (fun t => ⟨(c.m t).uA, (c.m t).uB⟩) c.z (fun t => mv_spec _ F)).1 Ct Ct' (fun p => mv o (gB p.1) (mv o (c.m p.2) F)) (fun t => ⟨rfl, rfl⟩)
    fun p => mv_gB _ _
  have p' (s : ℝ) (hs : |s| < δ) : Positive (mv o (gB s) F) := by simpa only [c.zero] using p (s, 0) hs (by simpa using δ0)
  exact ⟨δ, δ0, p', (P.boosts Ct Ct' F _ (fun t => ⟨rfl, rfl⟩) pF fun t => mv_gB t F).mono fun z hz => small_reach p' hz, d⟩

theorem strT (hD : StripDer) (ax : Axioms S G o) (K : Space S o) (P : Pieces K) : Str K P.T fun s => gT (s • e0) := by
  intro F pF c
  obtain ⟨δ, δ0, p, d⟩ := (hD S G o ax K P F pF (fun t => (c.m t).A) (fun t => (c.m t).B) (fun t => (c.m t).y) (fun t => mv o (c.m t) F)
    c.sA c.sB c.sy
    (fun t => ⟨(c.m t).uA, (c.m t).uB⟩) c.z (fun t => mv_spec _ F)).2 (fun p => mv o (gT (p.1 • e0)) (mv o (c.m p.2) F)) fun p => mv_gT _ _
  have p' (s : ℝ) (hs : |s| < δ) : Positive (mv o (gT (s • e0)) F) := by simpa only [c.zero] using p (s, 0) hs (by simpa using δ0)
  exact ⟨δ, δ0, p', (P.time F _ pF fun t => mv_gT _ F).mono fun z hz => small_reach p' hz, d⟩

/-- The derivative along the flow of the vector of a word. -/
theorem str_der (hS : OrbitSmooth) (ax : Axioms S G o) {K : Space S o} {U : Flow K.H} {g : ℝ → Mo} (h : Str K U g) (c : Crv)
    (hc : ∀ t, c.m t = g t) {F : Wd}
    (pF : Positive F) : HasDerivAt (fun t => U.u t (K.cls F)) (-I • tan K F c) 0 := by
  obtain ⟨δ, δ0, -, d, -⟩ := h F pF c
  have := flow_rule U δ0 d (by simpa only [hc] using (tan_der hS ax K pF c).2)
  rwa [← hc 0, c.zero] at this

/-- **Continuation in a closed subspace.** At imaginary parameters the vectors belong to positive words. -/
theorem str_mem (hM : StripMem) {K : Space S o} {U : Flow K.H} {g : ℝ → Mo} (h : Str K U g) (g0 : (g 0).A = 1 ∧ (g 0).B = 1 ∧ (g 0).y = 0)
    {D : Submodule ℂ (Fin 4 → K.H)} (hD : IsClosed (D : Set (Fin 4 → K.H))) {F : Wd} (pF : Positive F) (c : Fin 3 → Crv) (k : Fin 3 → Fin 3 → ℂ → ℂ)
    (dk : ∀ i j, Differentiable ℂ (k i j))
    (mem : ∀ s : ℝ, Positive (mv o (g s) F) →
      (Fin.cons (K.cls (mv o (g s) F)) fun i => ∑ j, k i j (s * I) • Tan K F (g s) (c j) : Fin 4 → K.H) ∈ D) (t : ℝ) :
    (Fin.cons (U.u t (K.cls F)) fun i => U.u t (∑ j, k i j t • tan K F (c j)) : Fin 4 → K.H) ∈ D := by
  choose δ δ0 p d0 d using fun j => h F pF (c j)
  let r : ℝ := min (δ 0) (min (δ 1) (δ 2))
  have r0 : 0 < r := lt_min (δ0 0) (lt_min (δ0 1) (δ0 2))
  have rj (j) : r ≤ δ j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have sub (j) : {z : ℂ | |z.im| < r} ⊆ {z | |z.im| < δ j} := fun z hz => lt_of_lt_of_le (show |z.im| < r from hz) (rj j)
  let q (z : ℂ) : Fin 4 → K.H := Fin.cons (U.u z.re (K.cls (mv o (g z.im) F))) fun i => ∑ j, k i j z • U.u z.re (Tan K F (g z.im) (c j))
  have dq : DifferentiableOn ℂ q {z | |z.im| < r} := by
    refine differentiableOn_pi.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (d0 0).mono (sub 0)
    · change DifferentiableOn ℂ (fun z => ∑ j, k i j z • U.u z.re (Tan K F (g z.im) (c j))) _
      exact DifferentiableOn.sum fun j _ => (dk i j).differentiableOn.smul ((d j).mono (sub j))
  have := hM (Fin 4 → K.H) D hD r r0 q dq (fun s hs => by
    have := mem s (p 0 s (lt_of_lt_of_le hs (rj 0)))
    convert this using 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q, FD.zero]) t
  convert this using 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [q, Fin.cons_zero, Complex.ofReal_re, Complex.ofReal_im, mv_one g0.1 g0.2.1 g0.2.2]
  · simp only [q, Fin.cons_succ, Complex.ofReal_re, Complex.ofReal_im, Tan_one K F g0.1 g0.2.1 g0.2.2, map_sum, map_smul]

/-- The first components are dense. -/
theorem first_dense (K : Space S o) {X : Set (Fin 4 → K.H)} (h : ∀ F, Positive F → ∃ p ∈ X, p 0 = K.cls F) :
    Dense {v : K.H | ∃ p ∈ Dc X, v = p 0} := by
  refine K.dense.mono fun v hv => ?_
  have : Submodule.span ℂ (K.cls '' {F | Positive F}) ≤ (Dc X).map (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => K.H) 0) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨F, pF, rfl⟩
    obtain ⟨p, hp, e⟩ := h F pF
    exact ⟨p, Dc_gen hp, e⟩
  obtain ⟨p, hp, e⟩ := this hv
  exact ⟨p, hp, e.symm⟩

end Fr
end Recon

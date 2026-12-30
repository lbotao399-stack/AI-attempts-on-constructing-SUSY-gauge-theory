import WardReal.Comm
import Recon.Proof.TubeContinuation

/-! # From Euclidean points to words

A vector that is orthogonal to all vectors at Euclidean points is orthogonal to all products of smeared fields on the vacuum. Applied twice, this gives the
Ward identity between words. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Set Function Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge Recon.Pairing

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

section one
variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- The product of the fields of a word. -/
def ops (T : Theory) (l : Word T.L) : Module.End ℂ T.U.smooth := (l.map fun p => T.field p.1 p.2).prod

theorem ops_append (l l' : Word T.L) (v : T.U.smooth) : ops T (l ++ l') v = ops T l (ops T l' v) := by
  simp [ops, Module.End.mul_apply]
theorem ops_cons (p : T.L × Test) (l : Word T.L) (v : T.U.smooth) : ops T (p :: l) v = T.field p.1 p.2 (ops T l v) := by
  simp [ops, Module.End.mul_apply]

/-- Compact supports. -/
def Cpt (l : Word T.L) : Prop := ∀ p ∈ l, HasCompactSupport p.2

/-- A vector orthogonal to the vectors at Euclidean points is orthogonal to the words. -/
theorem perp_words (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) {c : T.H}
    (h : ∀ k (V : Fin k → T.L), ∀ x ∈ later k, ⟪c, (A k V (euclid x) : T.H)⟫_ℂ = 0) {l : Word T.L} (hl : Cpt l) : ⟪c, (ops T l T.Ω : T.H)⟫_ℂ = 0 := by
  have all : ∀ k (V : Fin k → T.L), ∀ z ∈ tubeP k, ⟪c, (A k V z : T.H)⟫_ℂ = 0 := fun k V z hz => by
    obtain ⟨x, hx⟩ := exists_later k
    refine euclidUnique k (tubeP k) (tubeP_open k) (tubeP_convex k) (fun z => ⟪c, (A k V z : T.H)⟫_ℂ) (fun _ => 0) (hA.hol k V c)
      (differentiableOn_const _) x (euclid_memP hx) ?_ hz
    filter_upwards [(later_open k).mem_nhds hx] with y hy using h k V y hy
  cases l with
  | nil =>
    have := all 0 Fin.elim0 (euclid Fin.elim0) (euclid_memP ⟨fun i => i.elim0, fun i => i.elim0⟩)
    rw [hA.zero] at this
    simpa [ops] using this
  | cons p l =>
    let V : Fin (l.length + 1) → T.L := fun j => ((p :: l).get j).1
    let g : Fin (l.length + 1) → Test := fun j => ((p :: l).get j).2
    have cg : ∀ j, HasCompactSupport (g j) := fun j => hl _ ((p :: l).get_mem j)
    have e : (List.ofFn fun j => T.field (V j) (g j)).prod T.Ω = ops T (p :: l) T.Ω := by
      have : (List.ofFn fun j => T.field (V j) (g j)) = (p :: l).map fun p => T.field p.1 p.2 := by
        conv_rhs => rw [← List.ofFn_get (p :: l), List.map_ofFn]
        rfl
      rw [this, ops]
    obtain ⟨β, hβ, he⟩ := id hκ
    have li : EnLim T (fun ε => chain T l.length V g fun _ => κ ε) ((List.ofFn fun j => T.field (V j) (g j)).prod T.Ω) := fun k =>
      chainLimit_of damping T hT β κ hβ he l.length V g k
    have lz := (li.act hT hκ one_pos).zero
    rw [e] at lz
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := c)).inner lz) ((tendsto_const_nhds (x := (0 : ℂ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have pc := pointChain T hT κ hκ A hA l.length V g cg ε hε c
    rw [one_mul]
    refine Eq.trans ?_ pc
    symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have m := all _ V _ (pts_mem hε x)
    exact mul_eq_zero_of_right _ m

theorem cj_cpt {h : Test} (ch : HasCompactSupport h) : HasCompactSupport (GoT.Deriv.cj h) :=
  ch.comp_left (g := fun z : ℂ => conj z) (by simp)

/-- A word on the left side is a word on the other vector. -/
theorem exists_reverse (hT : Core T) : ∀ l : Word T.L, Cpt l → ∃ l' : Word T.L, Cpt l' ∧ ∀ u v : T.U.smooth,
    ⟪(u : T.H), (ops T l v : T.H)⟫_ℂ = ⟪(ops T l' u : T.H), (v : T.H)⟫_ℂ
  | [], _ => ⟨[], by simp [Cpt], fun u v => by simp [ops]⟩
  | p :: l, h => by
    obtain ⟨l', h', e⟩ := exists_reverse hT l fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨l' ++ [(T.star p.1, GoT.Deriv.cj p.2)], fun q hq => ?_, fun u v => ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact h' q hq
      · obtain rfl := List.mem_singleton.1 hq
        exact cj_cpt (h p (List.mem_cons_self ..))
    · rw [ops_cons, hT.laws.field_star p.1 p.2 (GoT.Deriv.cj p.2) (fun _ => rfl) _ u, e, ops_append, ops_cons]
      simp [ops]

end one

/-! ## One theory of the lattice limit -/

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-- **The Ward identity between words, for a homogeneous field.** -/
theorem ward_words (ax : Axioms S G o) (B : Built S G o M) {J : Fin 4 → M.T.L} {δ : Module.End ℂ M.T.L} (oJ : ∀ μ, M.T.par (J μ) = -J μ)
    (dJ : ∑ μ, M.T.der μ (J μ) = 0) {om : Word M.T.L → ℂ} (rep : Rep (kernelOf G M B.onto) om) (w : Ward M.T om J δ) {V : M.T.L} (hV : Homg M.T V)
    {a b : Word M.T.L} (ca : Cpt a) (cb : Cpt b) {f h : Test} {ρ τ r : ℝ} (hh : InDiamond ρ h) (ch : HasCompactSupport h) (hr : 2 * ρ + τ < r)
    (hf : ChargeProfile τ r f) :
    vev M.T (a ++ (J 0, f) :: (V, h) :: b) - vev M.T (a ++ (M.T.par V, h) :: (J 0, f) :: b) = vev M.T (a ++ (δ V, h) :: b) := by
  have hT : Core M.T := WedgeT.core B.fields B.relativity.spectrum
  obtain ⟨κ, hκ⟩ := heatExists
  obtain ⟨A, hA, -⟩ := allPointVectors M.T hT κ hκ
  -- lattice labels
  choose P hP oP using fun μ => lift_odd B (J μ) (oJ μ)
  obtain rfl : (fun μ => M.read (P μ)) = J := funext hP
  obtain ⟨Q', hQ'⟩ := B.onto (δ V)
  obtain ⟨Q, s, rfl, st, ps⟩ : ∃ (Q : Label) (s : ℂ), M.read Q = V ∧ (∀ μ, Statistics o Q (P μ) s) ∧ M.T.par V = s • V := by
    rcases hV with hV | hV
    · obtain ⟨Q, h1, h2⟩ := lift_even B V hV
      exact ⟨Q, 1, h1, fun μ => .inl ⟨h2, rfl⟩, by rw [hV, one_smul]⟩
    · obtain ⟨Q, h1, h2⟩ := lift_odd B V hV
      exact ⟨Q, -1, h1, fun μ => .inr ⟨h2, oP μ, rfl⟩, by rw [hV, neg_one_smul]⟩
  have cf : HasCompactSupport f := hf.1
  let Z : Module.End ℂ M.T.U.smooth := M.T.field (M.read (P 0)) f * M.T.field (M.read Q) h - s • (M.T.field (M.read Q) h * M.T.field (M.read (P 0)) f) -
    M.T.field (M.read Q') h
  have Zv (v : M.T.U.smooth) (u : M.T.H) : ⟪u, (Z v : M.T.H)⟫_ℂ = ⟪u, (M.T.field (M.read (P 0)) f (M.T.field (M.read Q) h v) : M.T.H)⟫_ℂ -
      s * ⟪u, (M.T.field (M.read Q) h (M.T.field (M.read (P 0)) f v) : M.T.H)⟫_ℂ - ⟪u, (M.T.field (M.read Q') h v : M.T.H)⟫_ℂ := by
    simp only [Z, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right]
  -- between vectors at Euclidean points
  have z0 : ∀ k (V : Fin k → M.T.L), ∀ x ∈ later k, ∀ m (V' : Fin m → M.T.L), ∀ x' ∈ later m,
      ⟪(A k V (euclid x) : M.T.H), (Z (A m V' (euclid x')) : M.T.H)⟫_ℂ = 0 := fun k V x hx m V' x' hx' => by
    rw [Zv, sub_eq_zero]
    exact element ax B hκ hA oJ dJ rep w hV hQ' st V V' hx hx' hh ch hr hf
  -- a word on the left side
  have z1 : ∀ l : Word M.T.L, Cpt l → ∀ m (V' : Fin m → M.T.L), ∀ x' ∈ later m, ⟪(ops M.T l M.T.Ω : M.T.H), (Z (A m V' (euclid x')) : M.T.H)⟫_ℂ = 0 :=
    fun l hl m V' x' hx' => by
      rw [← inner_conj_symm, perp_words hT hκ hA (fun k V x hx => by rw [← inner_conj_symm, z0 k V x hx m V' x' hx', map_zero]) hl, map_zero]
  -- the adjoint of `Z`
  have adj (u : M.T.U.smooth) : ∃ u' : M.T.U.smooth, ∀ v, ⟪(u : M.T.H), (Z v : M.T.H)⟫_ℂ = ⟪(u' : M.T.H), (v : M.T.H)⟫_ℂ := by
    let ad (X : M.T.L) (g : Test) : Module.End ℂ M.T.U.smooth := M.T.field (M.T.star X) (GoT.Deriv.cj g)
    have had (X : M.T.L) (g : Test) (u v : M.T.U.smooth) : ⟪(u : M.T.H), (M.T.field X g v : M.T.H)⟫_ℂ = ⟪(ad X g u : M.T.H), (v : M.T.H)⟫_ℂ :=
      hT.laws.field_star X g _ (fun _ => rfl) v u
    refine ⟨ad (M.read Q) h (ad (M.read (P 0)) f u) - conj s • ad (M.read (P 0)) f (ad (M.read Q) h u) - ad (M.read Q') h u, fun v => ?_⟩
    rw [Zv]
    simp only [had, Submodule.coe_sub, Submodule.coe_smul, inner_sub_left, inner_smul_left, Complex.conj_conj]
  have z2 : ∀ l : Word M.T.L, Cpt l → ⟪(ops M.T l M.T.Ω : M.T.H), (Z (ops M.T b M.T.Ω) : M.T.H)⟫_ℂ = 0 := fun l hl => by
    obtain ⟨u', hu'⟩ := adj (ops M.T l M.T.Ω)
    rw [hu']
    exact perp_words hT hκ hA (fun m V' x' hx' => by rw [← hu']; exact z1 l hl m V' x' hx') cb
  obtain ⟨a', ca', ha'⟩ := exists_reverse hT a ca
  have fin := z2 a' ca'
  have v3 (l : Word M.T.L) : vev M.T l = ⟪(M.T.Ω : M.T.H), (ops M.T l M.T.Ω : M.T.H)⟫_ℂ := rfl
  rw [Zv, ← ha', ← ha', ← ha', sub_eq_zero] at fin
  rw [v3, v3, v3, ops_append, ops_append, ops_append, ops_cons, ops_cons, ops_cons, ops_cons, ops_cons, ← hQ', ps]
  simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
  exact fin

end WardReal

import Recon.Compose.Poincare
import Recon.Stmt.PoincareParts

/-! # The node `StripDer`: the derivatives of a moved word are continued along the flows

First, compositions of motions of words. Then the family `(t, ε) ↦ cls (Fb (t, ε))` is smooth near zero by `OrbitSmooth`, for fixed `ε` it is
continued by the flow, and `HoloDer` gives the derivative in `ε`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace Rig


open Poin

/-! ## Compositions of motions -/

theorem euc_add (x y : E4) : euc (x + y) = euc x + euc y := by
  simp only [euc, PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label} {A B C C' : SL2}

theorem of_turned {F F' : Wd Label} (h : Turned o A B F F') : Rigid o A B 0 F F' :=
  h.imp fun _ _ h => ⟨h.1, fun x x' e => by rw [add_zero]; exact h.2 x x' e⟩

theorem to_turned {F F' : Wd Label} (h : Rigid o A B 0 F F') : Turned o A B F F' :=
  h.imp fun _ _ h => ⟨h.1, fun x x' e => by have := h.2 x x' e; rwa [add_zero] at this⟩

theorem of_moved {y : E4} {F F' : Wd Label} (h : Moved y F F') : Rigid o 1 1 y F F' :=
  h.imp fun _ _ h => ⟨h.1.trans (by rw [show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one]; rfl), fun x x' e => by
    rw [Plane.euc_inj' (show euc x' = euc x by simpa using e)]; exact h.2 x⟩

theorem to_moved {y : E4} {F F' : Wd Label} (h : Rigid o 1 1 y F F') : Moved y F F' :=
  h.imp fun _ _ h => ⟨h.1.trans (by rw [show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one]; rfl), fun x => h.2 x x (by simp)⟩

theorem one_mem : (1 : SL2).1 ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup (Fin 2) ℂ).one_mem

theorem trivial {F F' : Wd Label} (h : Rigid o 1 1 0 F F') : F' = F :=
  turned_unique one_mem one_mem (to_turned h) (to_turned (of_moved (List.forall₂_same.mpr fun p _ => ⟨rfl, fun x => by rw [add_zero]⟩)))

/-- A motion and then a rotation. The translation is turned too. -/
theorem then_turned (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {y y' : E4} (hy : euc y' = C.1 * euc y * C'.1ᵀ)
    {F F' F'' : Wd Label} (h : Rigid o A B y F F') (h' : Turned o C C' F' F'') : Rigid o (C * A) (C' * B) y' F F'' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  induction h generalizing F'' with
  | nil => cases h'; exact .nil
  | @cons p q l l' h _ ih =>
    cases h' with
    | @cons _ r _ l'' h' t =>
      refine .cons ⟨?_, fun x x' e => ?_⟩ (ih t)
      · rw [h'.1, h.1, ← Module.End.mul_apply, ← map_mul]; rfl
      · rw [h'.2 (R x + y) (x' + y') ?_, h.2 x (R x) (hR x)]
        rw [euc_add, euc_add, hR, hy, e, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

/-- A motion and then a translation. -/
theorem then_moved {y z : E4} {F F' F'' : Wd Label} (h : Rigid o A B y F F') (h' : Moved z F' F'') : Rigid o A B (y + z) F F'' := by
  induction h generalizing F'' with
  | nil => cases h'; exact .nil
  | @cons p q l l' h _ ih =>
    cases h' with
    | @cons _ r _ l'' h' t =>
      exact .cons ⟨h'.1.trans h.1, fun x x' e => by rw [← add_assoc, h'.2, h.2 x x' e]⟩ (ih t)

/-! ## The rotation in the plane `(x₀, x₃)` of the translation -/

/-- The third axis. -/
def ax3 : Fin 3 → ℝ := fun s => if s = 2 then 1 else 0

theorem euc_ct (t : ℝ) (y : E4) : euc (Plane.turn ax3 t y) = (Ct t).1 * euc y * (Ct' t).1ᵀ := by
  rw [Plane.euc_turn (by simp [ax3])]
  change _ = boost 2 (t * I) * euc y * ((boost 2 (t * I))ᵀ)ᵀ
  rw [Matrix.transpose_transpose, Plane.boost_half]; rfl

theorem turn_smooth {y : ℝ → E4} (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun p : ℝ × ℝ => Plane.turn ax3 p.1 (y p.2) := by
  refine contDiff_euclidean.mpr fun i => ?_
  have c (j : Fin 4) : ContDiff ℝ ∞ fun p : ℝ × ℝ => y p.2 j := contDiff_euclidean.mp (hy.comp contDiff_snd) j
  have cs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.1 := Real.contDiff_cos.comp contDiff_fst
  have sn : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.1 := Real.contDiff_sin.comp contDiff_fst
  have sm : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∑ s : Fin 3, ax3 s * y p.2 s.succ := ContDiff.sum fun s _ => contDiff_const.mul (c _)
  refine Fin.cases ?_ (fun s => ?_) i
  · exact (cs.mul (c 0)).add (sn.mul sm)
  · exact (c _).add ((((cs.sub contDiff_const).mul sm).sub (sn.mul (c 0))).mul contDiff_const)

theorem mul_smooth {A B : ℝ × ℝ → SL2} (hA : ∀ i j, ContDiff ℝ ∞ fun p => (A p).1 i j) (hB : ∀ i j, ContDiff ℝ ∞ fun p => (B p).1 i j) (i j : Fin 2) :
    ContDiff ℝ ∞ fun p => (A p * B p).1 i j := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

/-! ## The derivative in the second parameter -/

/-- A smooth family of motions that starts at the word itself, and is continued by a flow in the first parameter. -/
theorem strip (hS : OrbitSmooth Label) (hD : HoloDer) (ax : Axioms S G o) (K : Space S o) (U : Flow K.H) {F : Wd Label} (pF : Positive F) {A B : ℝ × ℝ → SL2}
    {y : ℝ × ℝ → E4} {Fb : ℝ × ℝ → Wd Label} (sA : ∀ i j, ContDiff ℝ ∞ fun p => (A p).1 i j) (sB : ∀ i j, ContDiff ℝ ∞ fun p => (B p).1 i j)
    (sy : ContDiff ℝ ∞ y) (u : ∀ p, (A p).1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B p).1 ∈ unitaryGroup (Fin 2) ℂ)
    (z : A (0, 0) = 1 ∧ B (0, 0) = 1 ∧ y (0, 0) = 0) (h : ∀ p, Rigid o (A p) (B p) (y p) F (Fb p))
    (hU : ∀ ε, Positive (Fb (0, ε)) → DifferentiableOn ℂ (fun z : ℂ => U.u z.re (K.cls (Fb (z.im, ε)))) {z | z.im ∈ reach fun t => Fb (t, ε)}) :
    ∃ δ > (0 : ℝ), (∀ p : ℝ × ℝ, |p.1| < δ → |p.2| < δ → Positive (Fb p)) ∧
      DifferentiableOn ℂ (fun z : ℂ => U.u z.re (deriv (fun ε => K.cls (Fb (z.im, ε))) 0)) {z | |z.im| < δ} := by
  have main := hS S G o ax K A B y sA sB sy u F Fb pF h
  have p0 : Positive (Fb (0, 0)) := by
    have := h (0, 0)
    rw [z.1, z.2.1, z.2.2] at this
    rw [trivial this]; exact pF
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp (main _ p0).1
  have pos (p : ℝ × ℝ) (h1 : |p.1| < δ) (h2 : |p.2| < δ) : Positive (Fb p) := hδ (by
    rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using h1) (by simpa [Real.dist_eq] using h2))
  refine ⟨δ, δ0, pos, hD K.H U (fun p => K.cls (Fb p)) δ δ0 (fun p hp => ?_) fun ε hε => ?_⟩
  · exact (main p (pos p (abs_lt.mpr hp.1) (abs_lt.mpr hp.2))).2.contDiffWithinAt
  · refine (hU ε (pos _ (by simpa using δ0) (abs_lt.mpr hε))).mono fun w (hw : |w.im| < δ) s hs => pos _ ?_ (abs_lt.mpr hε)
    exact lt_of_le_of_lt (by simpa using Set.abs_sub_left_of_mem_uIcc hs) hw

end Rig

open Poin Rig

/-- **The node `StripDer`, from `OrbitSmooth` and `HoloDer`.** -/
theorem stripDer_of (hS : OrbitSmooth Label) (hD : HoloDer) : StripDer Label := by
  intro S G o ax K P F pF A B y Fe sA sB sy u z h
  have sA' (i j) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (A p.2).1 i j := (sA i j).comp contDiff_snd
  have sB' (i j) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (B p.2).1 i j := (sB i j).comp contDiff_snd
  refine ⟨fun C C' Fb hC hF => ?_, fun Fb hF => ?_⟩
  · obtain rfl : C = Ct := funext fun t => Subtype.ext (hC t).1
    obtain rfl : C' = Ct' := funext fun t => Subtype.ext (hC t).2
    refine strip hS hD ax K P.B pF (A := fun p => Ct p.1 * A p.2) (B := fun p => Ct' p.1 * B p.2) (y := fun p => Plane.turn ax3 p.1 (y p.2))
      (mul_smooth Ct_smooth sA') (mul_smooth (fun i j => Ct_smooth j i) sB') (turn_smooth sy)
      (fun p => ⟨(unitaryGroup (Fin 2) ℂ).mul_mem (mem_Ct _) (u _).1, (unitaryGroup (Fin 2) ℂ).mul_mem (mem_Ct' _) (u _).2⟩) ⟨?_, ?_, ?_⟩
      (fun p => then_turned (u _).1 (u _).2 (euc_ct _ _) (h _) (hF p)) fun ε pε => ?_
    · simp only [Ct_zero.1, z.1, mul_one]
    · simp only [Ct_zero.2, z.2.1, mul_one]
    · refine Plane.euc_inj' ?_
      rw [euc_ct]; simp [z.2.2, euc]
    · have e : Fb (0, ε) = Fe ε := turned_zero (hF (0, ε))
      exact P.boosts Ct Ct' (Fe ε) (fun t => Fb (t, ε)) hC (e ▸ pε) fun t => hF (t, ε)
  · refine strip hS hD ax K P.T pF (A := fun p => A p.2) (B := fun p => B p.2) (y := fun p => y p.2 + p.1 • e0) sA' sB'
      ((sy.comp contDiff_snd).add (contDiff_fst.smul contDiff_const)) (fun p => u _) ⟨z.1, z.2.1, by simp [z.2.2]⟩
      (fun p => then_moved (h _) (hF p)) fun ε pε => ?_
    have e : Fb (0, ε) = Fe ε := Rig.trivial (o := o) (by have := of_moved (o := o) (hF (0, ε)); rwa [zero_smul] at this)
    exact P.time (Fe ε) (fun t => Fb (t, ε)) (e ▸ pε) fun t => hF (t, ε)

end Recon

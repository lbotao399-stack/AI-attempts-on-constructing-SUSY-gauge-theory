Exact native author Step22 literal basis transfer, strict PASS. Current author27e9295f target blob967fa99dc901bf0d66349b641fde1156cf62364c unchanged, exact compiled Target in author-39a-proof. Lean4.32.0 commit8c9756b28; one thread, --trust=0 -DwarningAsError=true -DmaxHeartbeats=1000000, cap180s, strict EXIT0. Source t06-uv20/donor/Step22LiteralMultilinear.lean SHA7e44b0f7322348f28941b64a8d8190e2dc866d12657512917195d332c7fd2c48; olean344e42d3a5330551bf0ab8b5d168e1fc7c114b4adc7fe92df2966326ed13dc38; log6a0f233b9807b3407ce2306e9b132de19c7570356a7e8273bdfb0d057bec4308. Axiom reports exactly:
'Paper.fourWickMultilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.actual_rows_nonWick_implies_literal' depends on axioms: [propext, Classical.choice, Quot.sound]

Actual author's finite domain endomorphisms, actual Wightman word and literal c3 list expression. Wick discrepancy is genuine complex MultilinearMap; full finite normalized numerical row expansion by map_sum and map_smul_univ proves nonzero discrepancy of any finite row of actual fermionic field labels gives some literal basis tuple of odd labels with exact author antisymmetrized pair-product failure. No fixed universal tuple across sectors or convergence of row matrices required. Actual same-sector short-distance comparison/free leading remains separate; no full Step22 or score.

Exact source:
```lean
import Paper.Target
import Mathlib.LinearAlgebra.Multilinear.Basic

namespace Paper
open Filter
open scoped InnerProductSpace SchwartzMap
noncomputable section
set_option simprocs false

private abbrev EndDomain (T : QuantumTheory) := T.domain →ₗ[ℂ] T.domain

private def pairRead {T : QuantumTheory} (Ω : T.domain) (A B : EndDomain T) : ℂ :=
  ⟪(Ω:T.H),(A (B Ω):T.H)⟫_ℂ

/-- Wick discrepancy of four actual operator columns. This expression
is separately complex-linear, so its vanishing on the literal finite
field labels forces vanishing on all numerical renormalized rows. -/
def fourWickDiscrepancy {T : QuantumTheory} (Ω : T.domain)
    (A : Fin 4 → EndDomain T) : ℂ :=
  ⟪(Ω:T.H),(A 0 (A 1 (A 2 (A 3 Ω))):T.H)⟫_ℂ -
    pairRead Ω (A 0) (A 1) * pairRead Ω (A 2) (A 3) +
    pairRead Ω (A 0) (A 2) * pairRead Ω (A 1) (A 3) -
    pairRead Ω (A 0) (A 3) * pairRead Ω (A 1) (A 2)

private lemma n01 : (0:Fin 4) ≠ 1 := by decide
private lemma n02 : (0:Fin 4) ≠ 2 := by decide
private lemma n03 : (0:Fin 4) ≠ 3 := by decide
private lemma n10 : (1:Fin 4) ≠ 0 := by decide
private lemma n12 : (1:Fin 4) ≠ 2 := by decide
private lemma n13 : (1:Fin 4) ≠ 3 := by decide
private lemma n20 : (2:Fin 4) ≠ 0 := by decide
private lemma n21 : (2:Fin 4) ≠ 1 := by decide
private lemma n23 : (2:Fin 4) ≠ 3 := by decide
private lemma n30 : (3:Fin 4) ≠ 0 := by decide
private lemma n31 : (3:Fin 4) ≠ 1 := by decide
private lemma n32 : (3:Fin 4) ≠ 2 := by decide

attribute [local simp] n01 n02 n03 n10 n12 n13 n20 n21 n23 n30 n31 n32

def fourWickMultilinear {T : QuantumTheory} (Ω : T.domain) :
    MultilinearMap ℂ (fun _ : Fin 4 => EndDomain T) ℂ :=
  MultilinearMap.mk' (fourWickDiscrepancy Ω)
    (by
      intro m i x y
      fin_cases i
      all_goals
        first
        | change fourWickDiscrepancy Ω (Function.update m 0 (x+y)) =
            fourWickDiscrepancy Ω (Function.update m 0 x) + fourWickDiscrepancy Ω (Function.update m 0 y)
        | change fourWickDiscrepancy Ω (Function.update m 1 (x+y)) =
            fourWickDiscrepancy Ω (Function.update m 1 x) + fourWickDiscrepancy Ω (Function.update m 1 y)
        | change fourWickDiscrepancy Ω (Function.update m 2 (x+y)) =
            fourWickDiscrepancy Ω (Function.update m 2 x) + fourWickDiscrepancy Ω (Function.update m 2 y)
        | change fourWickDiscrepancy Ω (Function.update m 3 (x+y)) =
            fourWickDiscrepancy Ω (Function.update m 3 x) + fourWickDiscrepancy Ω (Function.update m 3 y)
      all_goals (simp [fourWickDiscrepancy,pairRead]; ring))
    (by
      intro m i z x
      fin_cases i
      all_goals
        first
        | change fourWickDiscrepancy Ω (Function.update m 0 (z • x)) =
            z • fourWickDiscrepancy Ω (Function.update m 0 x)
        | change fourWickDiscrepancy Ω (Function.update m 1 (z • x)) =
            z • fourWickDiscrepancy Ω (Function.update m 1 x)
        | change fourWickDiscrepancy Ω (Function.update m 2 (z • x)) =
            z • fourWickDiscrepancy Ω (Function.update m 2 x)
        | change fourWickDiscrepancy Ω (Function.update m 3 (z • x)) =
            z • fourWickDiscrepancy Ω (Function.update m 3 x)
      all_goals (simp [fourWickDiscrepancy,pairRead,smul_eq_mul]; ring))

/-- A genuine finite row of actual literal field labels at each
insertion, with arbitrary scale-dependent numerical coefficients. -/
def fourFieldRows (T : QuantumTheory) {m : ℕ} (l : Fin 4 → Fin m → Field)
    (z : Fin 4 → Fin m → ℂ) (f : Fin 4 → 𝓢(Space,ℂ)) :
    Fin 4 → EndDomain T :=
  fun i => ∑ a, z i a • T.field (l i a) (f i)

/-- Exact author's third Interacting test for a specified vacuum. -/
def LiteralNonWickAt (T : QuantumTheory) (Ω : T.domain) : Prop :=
    ∃ (l : Fin 4 → Field) (f : Fin 4 → 𝓢(Space,ℂ)), (∀ j, (l j).fermionic) ∧
      let v := fun s : List (Fin 4) => ⟪(Ω:T.H), T.word (s.map fun j => (l j,f j)) Ω⟫_ℂ
      v [0,1,2,3] ≠ v [0,1] * v [2,3] - v [0,2] * v [1,3] + v [0,3] * v [1,2]

/-- A nonzero discrepancy in ANY genuine finite normalized row of
actual fermionic field labels yields some literal author basis tuple.
The chosen row can depend on the scale; no inverse-matrix convergence
or fixed universal component across sectors is needed. -/
theorem actual_rows_nonWick_implies_literal {T : QuantumTheory} (Ω : T.domain)
    {m : ℕ} (l : Fin 4 → Fin m → Field) (z : Fin 4 → Fin m → ℂ)
    (f : Fin 4 → 𝓢(Space,ℂ)) (ho : ∀ i a, (l i a).fermionic)
    (hn : fourWickDiscrepancy Ω (fourFieldRows T l z f) ≠ 0) :
    LiteralNonWickAt T Ω := by
  classical
  by_contra h
  apply hn
  change fourWickMultilinear Ω (fun i => ∑ a, z i a • T.field (l i a) (f i)) = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [MultilinearMap.map_smul_univ]
  have e : fourWickDiscrepancy Ω (fun i => T.field (l i (a i)) (f i)) = 0 := by
    by_contra! k
    apply h
    refine ⟨fun i => l i (a i), f, fun i => ho i (a i),?_⟩
    dsimp only
    intro eq
    apply k
    change ⟪(Ω:T.H),(T.field (l 0 (a 0)) (f 0)
      (T.field (l 1 (a 1)) (f 1)
      (T.field (l 2 (a 2)) (f 2)
      (T.field (l 3 (a 3)) (f 3) Ω))):T.H)⟫_ℂ =
      pairRead Ω (T.field (l 0 (a 0)) (f 0)) (T.field (l 1 (a 1)) (f 1)) *
      pairRead Ω (T.field (l 2 (a 2)) (f 2)) (T.field (l 3 (a 3)) (f 3)) -
      pairRead Ω (T.field (l 0 (a 0)) (f 0)) (T.field (l 2 (a 2)) (f 2)) *
      pairRead Ω (T.field (l 1 (a 1)) (f 1)) (T.field (l 3 (a 3)) (f 3)) +
      pairRead Ω (T.field (l 0 (a 0)) (f 0)) (T.field (l 3 (a 3)) (f 3)) *
      pairRead Ω (T.field (l 1 (a 1)) (f 1)) (T.field (l 2 (a 2)) (f 2)) at eq
    unfold fourWickDiscrepancy
    rw [eq]
    ring
  change (∏ i, z i (a i)) • fourWickDiscrepancy Ω (fun i => T.field (l i (a i)) (f i)) = 0
  rw [e,smul_zero]

end
end Paper
#print axioms Paper.fourWickMultilinear
#print axioms Paper.actual_rows_nonWick_implies_literal

```
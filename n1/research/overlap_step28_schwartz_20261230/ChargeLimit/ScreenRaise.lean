import ChargeLimit.ScreenGrade

/-! Adjoint insertions raise the length by one as well. The double graded action has exactly degree three. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

variable {A C : GNS.End} {n k : ℕ}

lemma Raises.bracket (ha : Raises k A) (hc : Raises n C) (s : ℂ) :
    Raises (k+n) (δ A C s) := by
  apply (ha.mul hc).sub
  rw [add_comm]
  exact (hc.mul ha).smul s

lemma adjoint (l : Paper.Field) (f : Test) : Raises 1 (reverseField l f) :=
  raises_sum fun j => (raises_prepend j (mirror f)).smul (conjugation l j)

lemma current (z y : ℂ) (μ α : Fin 4) (f : Test) : Raises 1 (Ward.current z y μ α f) :=
  raises_sum fun ρ => raises_sum fun σ => raises_sum fun β =>
    (raises_prepend (.strength ρ σ β) f).smul _

lemma currentAdj (z y : ℂ) (μ α : Fin 4) (f : Test) : Raises 1 (Ward.currentAdj z y μ α f) :=
  raises_sum fun ρ => raises_sum fun σ => raises_sum fun β =>
    (adjoint (.strength ρ σ β) f).smul _

lemma left (z y : ℂ) (α : Fin 2) (i : ℕ) : Raises 1 (Ward.left z y α i) :=
  current z y 3 (Fin.castAdd 2 α) (standard i)

lemma right (z y : ℂ) (α : Fin 2) (i : ℕ) : Raises 1 (Ward.right z y α i) :=
  currentAdj z y 3 (Fin.castAdd 2 α) (standard i)

lemma response (w : ℂ) (α : Fin 2) (b : Bool) (f : Test) :
    Raises 1 (Ward.response w α b f) := by
  cases b with
  | false => exact fun {_ _} _ => Submodule.zero_mem _
  | true =>
    simp only [Ward.response,if_true]
    apply Raises.smul
    exact raises_sum fun ρ => raises_sum fun σ => raises_sum fun β =>
      (raises_prepend (.strength ρ σ β) f).smul _

lemma momentum (q : Fin 4 → ℂ) (l : Paper.Field) (f : Test) : Raises 1 (Ward.momentum q l f) :=
  raises_sum fun μ => (raises_prepend l (partialTest f μ)).smul _

lemma twice {J K : ℕ → GNS.End} (hJ : ∀ i, Raises 1 (J i)) (hK : ∀ i, Raises 1 (K i))
    (n : ℕ) (l : Paper.Field) (f : Test) : Raises 3 (Ward.bracket J K n l f) := by
  have h := raises_prepend l f
  let i := innerIndex n
  let j := outerIndex n
  let s := Physical.sign (Physical.parity l)
  exact ((hJ j).bracket ((hK i).bracket h s) (-s)).add
    ((hK j).bracket ((hJ i).bracket h s) (-s))

lemma clock (z y : ℂ) : Raises 2 (Ward.clock z y) := by
  apply raises_sum
  intro a
  have h := currentAdj z y 3 (Fin.castAdd 2 a) (Cells.tile standard)
  have k := left z y a 11
  exact (h.mul k).add (k.mul h)

end ChargeLimit.Screen

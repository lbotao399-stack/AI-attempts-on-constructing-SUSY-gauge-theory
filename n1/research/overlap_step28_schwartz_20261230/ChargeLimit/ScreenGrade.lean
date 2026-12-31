import ChargeLimit.WardWords

/-! Exact lengths in the scalar word algebra. Grades are measured before passing to the quotient by zero vectors. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

def grade (n : ℕ) : Submodule ℂ Formal :=
  Submodule.span ℂ {v | ∃ b : Word, b.length = n ∧ v = ket b}

variable {n k : ℕ} {v : Formal} {b : Word} {A C : GNS.End}

lemma of_ket (b : Word) : ket b ∈ grade b.length :=
  Submodule.subset_span ⟨b,rfl,rfl⟩

lemma length (hv : v ∈ grade n) (hb : b ∈ v.support) : b.length = n := by
  by_contra h
  refine Finsupp.mem_support_iff.mp hb ?_
  clear hb
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨u,hh,rfl⟩ := hv
    exact Finsupp.single_eq_of_ne (show b ≠ u by rintro rfl; contradiction)
  | zero => rfl
  | add _ _ _ _ ih ik => rw [Finsupp.add_apply,ih,ik,add_zero]
  | smul z _ _ ih => rw [Finsupp.smul_apply,ih,smul_zero]

def Raises (k : ℕ) (A : GNS.End) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃v : Formal⦄, v ∈ grade n → A v ∈ grade (n+k)

lemma Raises.mul (ha : Raises k A) {l : ℕ} (hc : Raises l C) : Raises (k+l) (A*C) := by
  intro n v hv
  rw [Module.End.mul_apply,add_comm k l,← add_assoc]
  exact ha (hc hv)

lemma Raises.add (ha : Raises k A) (hc : Raises k C) : Raises k (A+C) :=
  fun {_ _} hv => (grade _).add_mem (ha hv) (hc hv)

lemma Raises.sub (ha : Raises k A) (hc : Raises k C) : Raises k (A-C) :=
  fun {_ _} hv => (grade _).sub_mem (ha hv) (hc hv)

lemma Raises.smul (ha : Raises k A) (z : ℂ) : Raises k (z • A) :=
  fun {_ _} hv => (grade _).smul_mem z (ha hv)

lemma raises_sum {ι : Type} [Fintype ι] {F : ι → GNS.End}
    (h : ∀ i, Raises k (F i)) : Raises k (∑ i, F i) := by
  intro n v hv
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => h i hv

lemma raises_prepend (l : Paper.Field) (f : Test) : Raises 1 (prepend l f) := by
  intro n v hv
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨b,rfl,rfl⟩ := hw
    rw [prepend_ket]
    exact of_ket ((l,f)::b)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul z _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ z ih

end ChargeLimit.Screen

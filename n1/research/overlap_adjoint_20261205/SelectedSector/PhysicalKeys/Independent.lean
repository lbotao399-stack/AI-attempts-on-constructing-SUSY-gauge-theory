import PhysicalKeys.Product

/-! Remove only zero-cost individual labels. Each occurrence now has one countable domain independent of all other occurrences and of the field. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

variable {s q h χ B : ℝ}

abbrev choice (s q h χ : ℝ) (i : Fin N) :=
  ↥(Function.support (charge A C k (i := i) s q h χ))

abbrev localChoices (s q h χ : ℝ) := ∀ i, choice A C k s q h χ (key i)

def forget (τ : localChoices A C k key s q h χ) : assignment A C k key :=
  fun i => (τ i).val

theorem forget_inj (s q h χ : ℝ) :
    Function.Injective (forget A C k key (s := s) (q := q) (h := h) (χ := χ)) :=
  fun _ _ e => funext fun i => Subtype.ext (congrFun e i)

theorem outside (s q h χ : ℝ) (τ : assignment A C k key)
    (bad : τ ∉ Set.range (forget A C k key (s := s) (q := q) (h := h) (χ := χ))) :
    payment A C k key s q h χ τ = 0 := by
  by_contra ne
  exact bad ⟨fun i => ⟨τ i,fun eq => ne (by
    have zero : ∏ j, charge A C k s q h χ (τ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) eq
    rw [payment,zero,zero_div])⟩,rfl⟩

variable [Fintype Y]

theorem choices_countable (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q χ : ℝ) (i : Fin N) :
    Countable (choice A C k s q h χ i) :=
  (one_slot A C k ha hh.le hs o p q χ i).1.countable_support.to_subtype

theorem local_countable (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q χ : ℝ) :
    Countable (localChoices A C k key s q h χ) := by
  letI : ∀ i : Fin n, Countable (choice A C k s q h χ (key i)) :=
    fun i => choices_countable A C k ha hh hs o p q χ (key i)
  unfold localChoices
  infer_instance

variable [LinearOrder Y]

theorem read_le (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (b : squareRows C.price q) (τ : assignment A C k key)
    (x : Ω) (y : Finset Y) :
    ‖reading A C k key h τ x y‖ ≤ payment A C k key s q h χ τ := by
  have g := fees_ge A C k key ha hc τ
  exact (le_mul_of_one_le_left (norm_nonneg _) g).trans
    ((Finset.single_le_sum (f := fun z => fees A C k key χ τ * ‖reading A C k key h τ x z‖)
      (fun _ _ => mul_nonneg (zero_le_one.trans g) (norm_nonneg _)) (Finset.mem_univ y)).trans
      (output_bound A C k key ha hh hc hs o b τ (fun _ => x)))

theorem independent_sum (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b : squareRows C.price q) (x : Ω) (y : Finset Y) :
    HasSum (fun τ : localChoices A C k key s q h χ =>
        reading A C k key h (forget A C k key τ) x y)
      (wordRead (A.read x) (C.read x) key h y) := by
  refine ((forget_inj A C k key s q h χ).hasSum_iff
    (f := fun τ => reading A C k key h τ x y) ?_).mpr (all_choices A C k key ha hh hs o p b x y)
  intro τ bad
  exact norm_le_zero_iff.mp ((read_le A C k key ha hh hc hs o b τ x y).trans_eq
    (outside A C k key s q h χ τ bad))

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.choice
#print axioms XuGap.PhysicalKeys.localChoices
#print axioms XuGap.PhysicalKeys.forget
#print axioms XuGap.PhysicalKeys.forget_inj
#print axioms XuGap.PhysicalKeys.outside
#print axioms XuGap.PhysicalKeys.choices_countable
#print axioms XuGap.PhysicalKeys.local_countable
#print axioms XuGap.PhysicalKeys.read_le
#print axioms XuGap.PhysicalKeys.independent_sum

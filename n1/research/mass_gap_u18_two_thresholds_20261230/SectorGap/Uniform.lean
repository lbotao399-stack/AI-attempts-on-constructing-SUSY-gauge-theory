import GoT.Proof.EnergyDense
import GoT.Proof.SymbolBound
import LatticeGap.Checks.NotZero

/-!
# A common set for all labels

IsLatticeLimit.bounded puts the almost-everywhere quantifier *inside*
the quantifier over the complex vector space of labels. Choose bounds
only on a countable spanning set, then use positivity of H and finite
linear combinations. This does not require the mass gap.
-/

noncomputable section

open scoped InnerProductSpace SchwartzMap
open MeasureTheory Filter Set GoT LatticeGap

namespace SectorGap

theorem energy_mono {T : Theory} (sp : T.U.SpectrumIn forwardCone) (w : T.U.smooth) :
    Monotone (fun k => ‖(T.U.energy k w : T.H)‖) := by
  apply monotone_nat_of_le_succ
  intro k
  let v := T.U.energy k w
  have pos := (Proof.EnergyDense Proof.SymbolBound T.H T.U sp).2.1 v
  have eq : T.U.energy (k + 1) w = v + T.U.P 0 v := by
    rw [PoincareRep.energy, pow_succ']
    rfl
  change ‖(v : T.H)‖ ≤ ‖(T.U.energy (k + 1) w : T.H)‖
  rw [eq, Submodule.coe_add]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq (𝕜 := ℂ)]
  change _ ≤ ‖(v : T.H)‖ ^ 2 + 2 * (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re +
    ‖(T.U.P 0 v : T.H)‖ ^ 2
  linarith [sq_nonneg ‖(T.U.P 0 v : T.H)‖]

variable {v : Vacua} {A : Set v.Λ} {V W : Label}

/-- One field bound on a specified set of vacua, with constants common to
all those vacua, all test functions and all smooth vectors. -/
def OnSet (v : Vacua) (A : Set v.Λ) (V : Label) : Prop :=
  ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ l ∈ A, ∀ (h : Test) w,
    ‖((v.T l).U.energy k ((v.T l).field (v.read l V) h w) : (v.T l).H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((v.T l).U.energy (k + N) w : (v.T l).H)‖

theorem OnSet.zero (v : Vacua) (A : Set v.Λ) : OnSet v A 0 := by
  refine ⟨0, fun k => ⟨0, ∅, le_rfl, fun l _ h w => ?_⟩⟩
  simp

theorem OnSet.smul (b : ℂ) (hv : OnSet v A V) : OnSet v A (b • V) := by
  obtain ⟨N, hN⟩ := hv
  refine ⟨N, fun k => ?_⟩
  obtain ⟨C, s, hc, e⟩ := hN k
  refine ⟨‖b‖ * C, s, mul_nonneg (norm_nonneg _) hc, fun l hl h w => ?_⟩
  simpa only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower, norm_smul,
    mul_assoc] using mul_le_mul_of_nonneg_left (e l hl h w) (norm_nonneg b)

theorem enlarge {T : Theory} (sp : T.U.SpectrumIn forwardCone) (w : T.U.smooth)
    {N M k : ℕ} {s t : Finset (ℕ × ℕ)} (hN : N ≤ M) (hs : s ⊆ t)
    {C : ℝ} (hc : 0 ≤ C) (h : Test) :
    C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) w : T.H)‖ ≤
      C * t.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + M) w : T.H)‖ := by
  have hi : s.sup (schwartzSeminormFamily ℂ E4 ℂ) ≤ t.sup (schwartzSeminormFamily ℂ E4 ℂ) :=
    Finset.sup_mono hs
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hi h) hc)
    (energy_mono sp w (Nat.add_le_add_left hN k)) (norm_nonneg _) (mul_nonneg hc (apply_nonneg _ _))

theorem OnSet.add (sp : ∀ l ∈ A, (v.T l).U.SpectrumIn forwardCone)
    (hv : OnSet v A V) (hw : OnSet v A W) : OnSet v A (V + W) := by
  obtain ⟨N, hn⟩ := hv
  obtain ⟨M, hm⟩ := hw
  refine ⟨max N M, fun k => ?_⟩
  obtain ⟨C, s, hc, e⟩ := hn k
  obtain ⟨D, t, hd, f⟩ := hm k
  refine ⟨C + D, s ∪ t, add_nonneg hc hd, fun l hl h w => ?_⟩
  simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((e l hl h w).trans ?_) ((f l hl h w).trans ?_))
  · exact enlarge (sp l hl) w (le_max_left N M) Finset.subset_union_left hc h
  · exact enlarge (sp l hl) w (le_max_right N M) Finset.subset_union_right hd h

/-- A conull measurable set with any extra a.e. property and field
bounds on *all* labels simultaneously. No countability of the set of
sectors or the scalar field is used. -/
theorem common_set {tr : Trajectory} {R : Renormalization tr} (limit : IsLatticeLimit R v)
    {p : v.Λ → Prop} (hp : ∀ᵐ l ∂v.μ, p l)
    (spec : ∀ l, p l → (v.T l).U.SpectrumIn forwardCone) :
    ∃ A : Set v.Λ, MeasurableSet A ∧ (∀ᵐ l ∂v.μ, l ∈ A) ∧
      (∀ l ∈ A, p l) ∧ ∀ V, OnSet v A V := by
  obtain ⟨S, count, span⟩ := LatticeGap.Zero.label_span
  haveI := count.to_subtype
  choose N hN using fun V : S => limit.bounded V.val
  choose C s bound using hN
  have b := ae_all_iff.2 fun V : S => ae_all_iff.2 (bound V)
  obtain ⟨B, sub, mb, nb⟩ := exists_measurable_superset_of_null (ae_iff.1 (hp.and b))
  have good (l) (hl : l ∈ Bᶜ) := not_not.mp (mt (@sub l) hl)
  refine ⟨Bᶜ, mb.compl, by simpa only [ae_iff, mem_compl_iff, not_not] using nb,
    fun l hl => (good l hl).1, fun V => ?_⟩
  have hv : V ∈ Submodule.span ℂ S := by rw [span]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun W _ => OnSet v Bᶜ W) ?_ (OnSet.zero v Bᶜ)
    (fun _ _ _ _ => OnSet.add (fun l hl => spec l (good l hl).1))
    (fun a _ _ => OnSet.smul a) hv
  intro W hW
  let i : S := ⟨W, hW⟩
  refine ⟨N i, fun k => ⟨|C i k|, s i k, abs_nonneg _, fun l hl h w => ?_⟩⟩
  exact ((good l hl).2 i k h w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)) (norm_nonneg _))

end SectorGap

#print axioms SectorGap.common_set

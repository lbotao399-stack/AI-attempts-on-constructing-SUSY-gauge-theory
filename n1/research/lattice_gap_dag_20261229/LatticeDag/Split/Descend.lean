import LatticeDag.Split.Charges.List
import LatticeDag.Split.Fields.Assemble2

/-!
# The limit theories are constructed

`exists_limits`: from reconstructed theories, a list of names with `MirrorList`, and `VariationDescends` there are limit theories with `Chosen`, `Named` and `Supplied`.
So these three are not conditions that a prover arranges.

The adjoint of labels is not a datum either: `Moves.ops` takes the lattice reflection `ρ` for it. `Moves` has the rotations and the derivatives only.
OA is `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open scoped ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes LatticeDag.Action LatticeDag.Xi LatticeDag.NameList

namespace LatticeDag.Construct

/-! ## Rotations and derivatives of labels; the adjoint is `ρ` -/

/-- Rotations and derivatives of labels: `FieldNodes.Ops` without the adjoint. -/
structure Moves where
  rot : SL2 × SL2 →* Module.End ℂ Label
  der : Fin 4 → Module.End ℂ Label
  der_dim : ∀ μ n, ∀ V ∈ Label.dim n, der μ V ∈ Label.dim (n + 2)
  rot_dim : ∀ g n, ∀ V ∈ Label.dim n, rot g V ∈ Label.dim n
  rot_poly : ∀ (V : Label) (ℓ : Label →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (rot (A, B) V) = p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

/-- The operations with the reflection `ρ` of the time axis for the adjoint. This is the adjoint of the notes.
[OA overlap_schedule_symmetry_dec26.md, §9 (b), l.610-612: "Let `θ` be the reflection `x_4→-x_4`, and let `V↦θV` be the antilinear map on `Q_w̄` for which the reflection `Θ` of the functional maps
`Ō(V;g)` to `Ō(θV;ḡ∘θ)`."] -/
def Moves.ops (m : Moves) : Ops where
  star := ρ
  rot := m.rot
  der := m.der
  star_dim _ _ h := lrefl_dim _ h
  der_dim := m.der_dim
  rot_dim := m.rot_dim
  rot_poly := m.rot_poly

variable {P : Programme}

/-- `AdjointIsReflection` is no condition any more. -/
theorem adjoint_ops (op : Selection P.R → Moves) (G : Selection P.R → Points) {D : BoundsSplit.Notes P.tr} (θ : ∀ V, D.θ 0 V = ρ V) :
    AdjointIsReflection (P := P) ⟨fun s => (op s).ops, G⟩ D := fun s V => by
  rw [θ]; change ρ V - ρ V ∈ _; rw [sub_self]; exact zero_mem _

/-! ## The list -/

/-- **Condition on the list of names.** `NameList.MirrorNames`, and `δ̄` is the mirror of `δ`. The sign is that of `Action.starVariation`, `(δ_α V)^* = δ̄_α ((par V)^*)`, which is a theorem for the
charges of `J` and `J̄` with the sign of `MirrorNames.J`; put `W = (par V)^*`.
[OA overlap_schedule_symmetry_dec26.md, §8 (b), l.576: "`J̄` is the reflection of `J`"; Theorem 1, l.104: "and the mirror of the second line"] -/
structure MirrorList (n : Names) : Prop extends MirrorNames n where
  δb : ∀ α V, n.δb α V = ρ (n.δ α (ρ (lpar V)))

/-- `mirrored n` has the condition for every `n`. -/
theorem mirrorList_mirrored (n : Names) : MirrorList (mirrored n) := { mirror_mirrored n with δb := fun _ _ => rfl }

/-- All conditions on one list. No limit and no programme occurs. -/
structure ListConditions (n : Names) : Prop where
  name : PlusName n
  odd : Energy.OddNames n
  dims : NameDims n
  mirror : MirrorList n

/-- **The conditions on the list hold together**: they can be made from `φ, R, J, Θ, δ` with the right dimensions, a plus bilinear `φ` and an odd `J`. -/
theorem listConditions_mirrored {n : Names} (h1 : PlusName n) (h2 : ∀ μ α, lpar (n.J μ α) = -n.J μ α) (h3 : n.φ ∈ Label.dim 6 ∧ (∀ μ, n.R μ ∈ Label.dim 6) ∧
    ∀ α k, ∀ V ∈ Label.dim k, n.δ α V ∈ Label.dim (k + 1)) : ListConditions (mirrored n) :=
  have ⟨a, b, c, _⟩ := exists_list h1 h2 h3
  ⟨a, b, c, mirrorList_mirrored n⟩

/-- There is such a list, so the four conditions do not contradict each other. This one has `δ = 0` and cannot serve for the leaves: `ChargesAct` excludes it.
The list of the notes is covered by `listConditions_mirrored`. -/
theorem listConditions_exists : ∃ n : Names, n.φ = plusLabel ∧ ListConditions n :=
  ⟨mirrored ⟨plusLabel, 0, 0, 0, 0, 0, 0, 0⟩, rfl, listConditions_mirrored ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (fun _ _ => by simp)
    ⟨plusLabel_dim, fun _ => zero_mem _, fun _ _ _ _ => zero_mem _⟩⟩

/-! ## The descent of the variation -/

/-- **A theorem now**: it follows from the leaf `Ordered.WardBesideHalf` (`Ordered.descends_of_half`). The variation of a label whose field is 0 is a label whose field is 0. There is no premise on the vacuum energy. For `δ̄` it is proved (`descends_bar`).
[OA overlap_schedule_symmetry_dec26.md, Theorem 1, l.92-94: "Nothing is assumed on the vacuum energy. For each `w̄` there are unique linear maps `Q_α, Q̄_α̇ : 𝒬_w̄ → 𝒬_{w̄+1/2}` ..."; §5, l.334-336:
"*Uniqueness and descent.* The maps are unique by the definition of `𝒩_w̄`. If `V ∈ 𝒩_w̄`, then `Ō(V;g)` vanishes beside the product of `W` and the shell. So the left sides are zero, and the maps are
defined on `𝒬_w̄`."]
The note has one pair of sequences, and the list `n` has one `δ` for all selections. This is a remark of ours, not of the note: on a trajectory that is thinned until all words converge, all selections have
the same functions `G`, so the same null labels and the same `Q_α`, and any lift of `Q_α` to labels serves. `P.tr` may be thinned in the root.
Not trivial: it is false for a `δ` that takes a null label to the label of `φ`. It says nothing about which `δ` is meant; that is said by `WardBesideHalf` and the leaves about the charges. -/
def VariationDescends (E : Euclid P) (n : Names) : Prop := ∀ s α V, V ∈ null (E.G s) → n.δ α V ∈ null (E.G s)

/-! ## The construction -/

section
variable {E : Euclid P} (built : ∀ s, ∃ M, Built s.S (E.G s) (E.o s) M)
include built

/-- The reflection keeps the null labels. -/
theorem null_ρ (star : ∀ s, (E.o s).star = ρ) (s) {V : Label} (h : V ∈ null (E.G s)) : ρ V ∈ null (E.G s) := by
  obtain ⟨M, B⟩ := built s
  have k (V) : M.read V = 0 ↔ V ∈ null (E.G s) := by rw [← B.ker, LinearMap.mem_ker]
  rw [← k, ← star s, ← B.star, (k V).2 h, map_zero]

/-- The parity of the lattice keeps the null labels. -/
theorem null_lpar (pa : Split.ParityIsLattice E) (s) {V : Label} (h : V ∈ null (E.G s)) : lpar V ∈ null (E.G s) := by
  obtain ⟨M, B⟩ := built s
  have k (V) : M.read V = 0 ↔ V ∈ null (E.G s) := by rw [← B.ker, LinearMap.mem_ker]
  rw [← k, (null_iff B _ _).1 (pa s V), Ops.par, ← B.rot, (k V).2 h, map_zero]

/-- `VariationDescends` for `δ̄`. -/
theorem descends_bar (star : ∀ s, (E.o s).star = ρ) (pa : Split.ParityIsLattice E) {n : Names} (m : MirrorList n) (d : VariationDescends E n) (s α V)
    (h : V ∈ null (E.G s)) : n.δb α V ∈ null (E.G s) := by
  rw [m.δb]
  exact null_ρ built star s (d s α _ (null_ρ built star s (null_lpar built pa s h)))

/-- **The limit theories.** Only `limit` changes in `P`. -/
theorem exists_limits (star : ∀ s, (E.o s).star = ρ) (pa : Split.ParityIsLattice E) {n : Names} (m : MirrorList n) (d : VariationDescends E n) :
    ∃ l : Selection P.R → Mixture, Chosen (withLimit P l) ⟨E.o, E.G⟩ ∧ Named (withLimit P l) n ∧ Supplied (withLimit P l) := by
  obtain ⟨l, c, na⟩ := exists_named P E n built d (descends_bar built star pa m d)
  obtain ⟨l', -, c', na', su⟩ := exists_supplied ⟨P.tr, P.R, l⟩ ⟨E.o, E.G⟩ n built c na
  exact ⟨l', c', na', su⟩

end

/-- It is necessary for `Named`. -/
theorem descends_of_named {E : Euclid P} (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) {n : Names} (named : Named P n) : VariationDescends E n :=
  fun s α V h => (keeps_null built named s α V h).1

/-- It is not trivially true: when some label `≠ 0` is null and some label is not, there is a list for which it is false. -/
theorem descends_false {E : Euclid P} (n : Names) {s : Selection P.R} {V W : Label} (h : V ∈ null (E.G s)) (h0 : V ≠ 0) (h' : W ∉ null (E.G s)) :
    ∃ δ, ¬VariationDescends E { n with δ := δ } := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ Label, f V ≠ 0 := by
    by_contra c; push_neg at c; exact h0 ((Module.forall_dual_apply_eq_zero_iff ℂ V).1 c)
  refine ⟨fun _ => f.smulRight ((f V)⁻¹ • W), fun d => h' ?_⟩
  have := d s 0 V h
  simpa [smul_smul, mul_inv_cancel₀ hf] using this

end LatticeDag.Construct

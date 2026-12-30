import LatticeDag.Split.Charges.Half
import LatticeDag.Split.Fields.Words
import LatticeDag.Renorm
import LatticeDag.PlusName
import LatticeDag.Energy.Odd
import LatticeDag.TwistedReal
import XuGap.ActualU1AdjointAlgebraU01

/-!
# The mirror condition on the list of names

`MirrorNames n` speaks about the list `n` only, with the lattice reflection of labels. That the limit theories have the mirror property is proved
(`mirrorT_of_names`). `exists_list` and `exists_programme` show that all choices about names and limits can be made together.

Two texts of the notes fix the signs. For `J`: OA `overlap_schedule_symmetry_dec26.md` §8: "$\bar J$ is the reflection of $J$". For `Θ`: OA
`overlap_stress_generators_dec26.md` Lemma 1 (b): "The reflection $\Theta_4$ at $x_4=0$ maps $\Theta_{\mu\nu}$ to
$\epsilon_\mu\epsilon_\nu\Theta_{\mu\nu}$ at the reflected point, with $\epsilon_4=-1$ and $\epsilon_k=1$." For `φ`: OA
`overlap_supercharge_action_dec25.md` Step 2 of the proof of Theorem 4: "It exchanges the chiralities and $\theta B_1=\zeta B_2$, $\theta B_2=\zeta B_1$".
For `R` no sentence was found. It follows from the notes: the reflection of the first line of (17) of `overlap_supercharge_algebra_dec25.md` is the
second one with `ε_μ θ R_μ` in place of `R_μ`, and both lines are in the notes for the same `R`. So the difference of the two is a field that no charge
moves, and it is 0. For the fields of the notes the mean in `mirrored` thus changes `R` and `Θ` by null labels only, and it is harmless: the leaves on the
lattice, `FluxFormulaHalf` and `ConservedBeside`, name `J` and `J̄` only, and all other leaves see `R` and `Θ` as fields of the limit theory.
-/

noncomputable section

open scoped ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes LatticeDag.Action LatticeDag.Xi XuGap.ActualFiniteSU2OverlapU01

namespace LatticeDag.NameList

/-- The reflection of the time axis on labels. The time axis of `E4` is the lattice direction `0 - 1 = 3`. It is `D.θ 0` by `OneMap.Renorm`. -/
def ρ : Label →ₛₗ[starRingEnd ℂ] Label := lrefl (0 - 1)

theorem ρρ (V : Label) : ρ (ρ V) = V := lrefl_lrefl _ V
theorem ρ_lpar (V : Label) : ρ (lpar V) = lpar (ρ V) := lrefl_lpar _ V

/-- **Condition on the list of names**, as `Xi.PlusName`. The reflection of the time axis takes `φ` to a multiple of `φ̄` and `J` to `J̄`, and `R` and `Θ` are real.
Sources: see the head of this file. -/
structure MirrorNames (n : Names) : Prop where
  φ : ∃ c : ℂ, c ≠ 0 ∧ ρ n.φ = c • n.φb
  R : ∀ μ, ρ (n.R μ) = sg μ • n.R μ
  J : ∀ μ α, ρ (n.J μ α) = -(sg μ • n.Jb μ α)
  Θ : ∀ μ ν, ρ (n.Θ μ ν) = (sg μ * sg ν) • n.Θ μ ν

variable {P : Programme} {E : Euclid P}

/-- **The mirror property of a limit theory**, from the condition on the list. Nothing is assumed on the vacuum energy. -/
theorem mirrorT_of_names {D : BoundsSplit.Notes P.tr} (ad : AdjointIsReflection E D) (θ : ∀ V, D.θ 0 V = ρ V) {n : Names} (m : MirrorNames n)
    {s : Selection P.R} (h : HasNames n (P.limit s)) (B : Built s.S (E.G s) (E.o s) (P.limit s)) : MirrorT (P.limit s).T := by
  have k (V : Label) : (P.limit s).T.star ((P.limit s).read V) = (P.limit s).read (ρ V) := by
    rw [B.star, ← θ]; exact ((null_iff B _ _).1 (ad s V)).symm
  obtain ⟨c, c0, hc⟩ := m.φ
  exact ⟨⟨c, c0, by rw [← h.φ, k, hc, map_smul, h.φb]⟩, fun μ => by rw [← h.R, k, m.R, map_smul],
    fun μ α => by rw [← h.J, k, m.J, map_neg, map_smul, h.Jb], fun μ ν => by rw [← h.Θ, k, m.Θ, map_smul]⟩

/-- The earlier form `Action.MirrorNames P`, with the premises that `part_of_facts` has at this place. -/
theorem mirrorNames_of_list {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (ad : AdjointIsReflection E D) (re : OneMap.Renorm X D) {n : Names} (named : Named P n) (m : MirrorNames n) : Action.MirrorNames P :=
  fun s _ => mirrorT_of_names ad (re.reflection 0) m (named s) (built l c chosen s)

/-! ## The conditions on the list hold together -/

/-- The list with the mirror property made from `n`: `φ, J, δ` are the same, `φ̄, J̄, δ̄` are their reflections, `R` and `Θ` the means over the reflection. -/
def mirrored (n : Names) : Names where
  φ := n.φ
  φb := ρ n.φ
  R μ := (1 / 2 : ℂ) • (n.R μ + sg μ • ρ (n.R μ))
  J := n.J
  Jb μ α := -(sg μ • ρ (n.J μ α))
  Θ μ ν := (1 / 2 : ℂ) • (n.Θ μ ν + (sg μ * sg ν) • ρ (n.Θ μ ν))
  δ := n.δ
  δb α := { toFun := fun V => ρ (n.δ α (ρ (lpar V)))
            map_add' := fun V W => by simp only [map_add]
            map_smul' := fun c V => by simp only [LinearMap.map_smulₛₗ, map_smul, RingHom.id_apply, Complex.conj_conj] }

theorem sgsg (μ ν) : (sg μ * sg ν) * (sg μ * sg ν) = 1 := by linear_combination (sg ν * sg ν) * sg_sq μ + sg_sq ν

/-- A mean over the reflection with a sign is real with this sign. -/
theorem mean_real {e : ℂ} (h1 : conj e = e) (h2 : e * e = 1) (V : Label) :
    ρ ((1 / 2 : ℂ) • (V + e • ρ V)) = e • ((1 / 2 : ℂ) • (V + e • ρ V)) := by
  rw [LinearMap.map_smulₛₗ, map_add, LinearMap.map_smulₛₗ, h1, ρρ, map_div₀, map_one, Complex.conj_ofNat, smul_comm e, smul_add e, smul_smul e e, h2, one_smul,
    add_comm]

theorem mean_same {e : ℂ} (h2 : e * e = 1) {V : Label} (h : ρ V = e • V) : (1 / 2 : ℂ) • (V + e • ρ V) = V := by
  rw [h, smul_smul, h2]; module

theorem mirror_mirrored (n : Names) : MirrorNames (mirrored n) where
  φ := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  R μ := mean_real (sg_conj μ) (sg_sq μ) _
  J μ α := by simp only [mirrored, smul_neg, neg_neg, smul_smul, sg_sq, one_smul]
  Θ μ ν := mean_real (by rw [map_mul, sg_conj, sg_conj]) (sgsg μ ν) _

/-- **The four conditions on the list hold together.** -/
theorem exists_list {n : Names} (h1 : PlusName n) (h2 : ∀ μ α, lpar (n.J μ α) = -n.J μ α) (h3 : n.φ ∈ Label.dim 6 ∧ (∀ μ, n.R μ ∈ Label.dim 6) ∧
      ∀ α k, ∀ V ∈ Label.dim k, n.δ α V ∈ Label.dim (k + 1)) :
    PlusName (mirrored n) ∧ Energy.OddNames (mirrored n) ∧ NameDims (mirrored n) ∧ MirrorNames (mirrored n) := by
  have d {k} {V : Label} (h : V ∈ Label.dim k) : ρ V ∈ Label.dim k := lrefl_dim _ h
  refine ⟨h1, fun μ α => ⟨h2 μ α, ?_⟩, ⟨h3.1, d h3.1, fun μ => ?_, fun α k V hV => ⟨h3.2.2 α k V hV, d (h3.2.2 α k _ (d (lpar_dim hV)))⟩⟩, mirror_mirrored n⟩
  · simp only [mirrored, map_neg, map_smul, ← ρ_lpar, h2, smul_neg]
  · exact Submodule.smul_mem _ _ (add_mem (h3.2.1 μ) (Submodule.smul_mem _ _ (d (h3.2.1 μ))))

/-- If `n` has the mirror property already, only the factor of `φ̄` changes, and `δ̄` becomes the mirror of `δ`. -/
theorem mirrored_of_mirror {n : Names} (m : MirrorNames n) : ∃ c : ℂ, c ≠ 0 ∧ mirrored n = { n with φb := c • n.φb, δb := (mirrored n).δb } := by
  obtain ⟨c, c0, hc⟩ := m.φ
  refine ⟨c, c0, ?_⟩
  have r : (mirrored n).R = n.R := funext fun μ => mean_same (sg_sq μ) (m.R μ)
  have t : (mirrored n).Θ = n.Θ := funext fun μ => funext fun ν => mean_same (sgsg μ ν) (m.Θ μ ν)
  have j : (mirrored n).Jb = n.Jb := funext fun μ => funext fun α => by
    change -(sg μ • ρ (n.J μ α)) = _
    rw [m.J, smul_neg, neg_neg, smul_smul, sg_sq, one_smul]
  have f : (mirrored n).φb = c • n.φb := hc
  calc mirrored n = ⟨(mirrored n).φ, (mirrored n).φb, (mirrored n).R, (mirrored n).J, (mirrored n).Jb, (mirrored n).Θ, (mirrored n).δ, (mirrored n).δb⟩ := rfl
    _ = _ := by rw [r, t, j, f]; rfl

/-! ## A list -/

theorem adjColor_orth (u : SU2) (b c : Fin 3) : ∑ a, (adjColor u a b : ℂ) * adjColor u a c = if b = c then 1 else 0 := by
  have h := congrFun (congrFun (XuGap.ActualU1AdjointAlgebraU01.adjoint_unitaryL u) b) c
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by
    change _ = star (adjColor u a b : ℂ) * (adjColor u a c : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]

/-- A colour singlet of two factors is invariant under the turns. -/
theorem turn_pair (u : SU2) (p q : Letter) : turn u (∑ a : Fin 3, FreeAlgebra.ι ℂ ((p, a) : Factor) * FreeAlgebra.ι ℂ ((q, a) : Factor)) =
    ∑ a : Fin 3, FreeAlgebra.ι ℂ ((p, a) : Factor) * FreeAlgebra.ι ℂ ((q, a) : Factor) := by
  simp only [map_sum, map_mul, turn_ι, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, adjColor_orth, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem plusRaw_dim : plusRaw ∈ polyDim 6 := by
  constructor
  · refine Submodule.smul_mem _ _ (sum_mem fun α _ => sum_mem fun β _ => sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨[(.gluino [] α, a), (.gluino [] β, a)], by simp, by simp [wordWeight, Letter.weight], by simp [word]⟩
  · intro u
    unfold plusRaw
    simp only [← Finset.smul_sum, map_smul, map_sum (turn u) _ (Finset.univ : Finset (Fin 4)), turn_pair]

/-- The label of the plus bilinear. -/
def plusLabel : Label := ⟨classicalZero.mkQ plusRaw, Submodule.mem_iSup_of_mem 6 ⟨_, plusRaw_dim, rfl⟩⟩

theorem plusLabel_dim : plusLabel ∈ Label.dim 6 := ⟨_, plusRaw_dim, rfl⟩

/-- **There is a list with all four conditions**, with the plus bilinear for `φ`. -/
theorem list_exists : ∃ n : Names, n.φ = plusLabel ∧ PlusName n ∧ Energy.OddNames n ∧ NameDims n ∧ MirrorNames n :=
  ⟨mirrored ⟨plusLabel, 0, 0, 0, 0, 0, 0, 0⟩, rfl, exists_list ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (fun _ _ => by simp)
    ⟨plusLabel_dim, fun _ => zero_mem _, fun _ _ _ _ => zero_mem _⟩⟩

/-! ## All choices about the limits together -/

/-- `P` with other limit theories. -/
def withLimit (P : Programme) (l : Selection P.R → Mixture) : Programme := ⟨P.tr, P.R, l⟩

/-- **All choices about names and limits can be made together**, for every list `n` with a plus bilinear, odd `J`, the right dimensions, and a `δ` that keeps the null labels.
The new programme differs in `limit` only. -/
theorem exists_programme (P : Programme) (E : Euclid P) (D : BoundsSplit.Notes P.tr) (built : ∀ s, ∃ M, Built s.S (E.G s) (E.o s) M)
    (ad : AdjointIsReflection E D) (θ : ∀ V, D.θ 0 V = ρ V) (pa : Split.ParityIsLattice E) {n : Names} (h1 : PlusName n)
    (h2 : ∀ μ α, lpar (n.J μ α) = -n.J μ α)
    (h3 : n.φ ∈ Label.dim 6 ∧ (∀ μ, n.R μ ∈ Label.dim 6) ∧ ∀ α k, ∀ V ∈ Label.dim k, n.δ α V ∈ Label.dim (k + 1))
    (h4 : ∀ s α V, V ∈ null (E.G s) → n.δ α V ∈ null (E.G s)) :
    ∃ l : Selection P.R → Mixture, Chosen (withLimit P l) ⟨E.o, E.G⟩ ∧ Named (withLimit P l) (mirrored n) ∧ Supplied (withLimit P l) ∧
      PlusName (mirrored n) ∧ Energy.OddNames (mirrored n) ∧ NameDims (mirrored n) ∧ MirrorNames (mirrored n) := by
  have nρ (s) (V : Label) (h : V ∈ null (E.G s)) : ρ V ∈ null (E.G s) := by
    obtain ⟨M, B⟩ := built s
    have k (V) : M.read V = 0 ↔ V ∈ null (E.G s) := by rw [← B.ker, LinearMap.mem_ker]
    rw [← k, ← θ, (null_iff B _ _).1 (ad s V), ← B.star, (k V).2 h, map_zero]
  have np (s) (V : Label) (h : V ∈ null (E.G s)) : lpar V ∈ null (E.G s) := by
    obtain ⟨M, B⟩ := built s
    have k (V) : M.read V = 0 ↔ V ∈ null (E.G s) := by rw [← B.ker, LinearMap.mem_ker]
    rw [← k, (null_iff B _ _).1 (pa s V), Ops.par, ← B.rot, (k V).2 h, map_zero]
  obtain ⟨l, c, na⟩ := exists_named P E (mirrored n) built h4 fun s α V hV => nρ s _ (h4 s α _ (nρ s _ (np s V hV)))
  obtain ⟨l', -, c', na', su⟩ := exists_supplied ⟨P.tr, P.R, l⟩ ⟨E.o, E.G⟩ (mirrored n) built c na
  exact ⟨l', c', na', su, exists_list h1 h2 h3⟩

/-- The converse for the last premise: `Named` contains the claim that `δ` and `δ̄` keep the null labels. This is a claim about the limit, not a choice. -/
theorem keeps_null {P : Programme} {E : Euclid P} (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) {n : Names} (named : Named P n) (s : Selection P.R)
    (α : Fin 2) (V : Label) (h : V ∈ null (E.G s)) : n.δ α V ∈ null (E.G s) ∧ n.δb α V ∈ null (E.G s) := by
  have k (V) : (P.limit s).read V = 0 ↔ V ∈ null (E.G s) := by rw [← (built s).ker, LinearMap.mem_ker]
  rw [← k, ← k, (named s).δ, (named s).δb, (k V).2 h, map_zero, map_zero]
  exact ⟨rfl, rfl⟩

/-- **The other choices do not mention `limit`.** With `Energy.Choice P.tr`, `PlusName n`, `OddNames n`, `NameDims n`, `MirrorNames n`, in whose texts no programme
or only `P.tr` occurs, these are all conditions of `part_of_facts` that are not leaves, apart from `Chosen`, `Named` and `Supplied`. The last three are about `limit`; `Construct.exists_limits` gives them. -/
theorem others_without_limit (P : Programme) (l : Selection P.R → Mixture) (E : Euclid P) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) :
    (OneMap.Renorm X D → OneMap.Renorm (P := withLimit P l) { X with } D) ∧
      (AdjointIsReflection E D → AdjointIsReflection (P := withLimit P l) ⟨E.o, E.G⟩ D) ∧
      (Split.ParityIsLattice E → Split.ParityIsLattice (P := withLimit P l) ⟨E.o, E.G⟩) :=
  ⟨fun h => ⟨h.fields, h.notes, h.atZero, h.generators, h.reflection, h.scalar, h.linear, h.shift, h.plus⟩, id, id⟩

/-! ## The two parts of `Supplied` -/

/-- The variations of the currents do not mention the charges. -/
theorem variations_withQ {T : Theory} (Q Qb) : Charges.CurrentVariationsT (withQ T Q Qb) ↔ Charges.CurrentVariationsT T :=
  ⟨fun h => ⟨h.δR, h.δbR, h.J_trace, h.Jb_trace, h.δbJ, h.δJb⟩, fun h => ⟨h.δR, h.δbR, h.J_trace, h.Jb_trace, h.δbJ, h.δJb⟩⟩

/-- The action of the charges does not mention the numbers `a, r, r̄`. -/
theorem action_withNumbers {T : Theory} (a r rb) : Charges.ChargeActionT (withNumbers T a r rb) ↔ Charges.ChargeActionT T :=
  ⟨fun h => ⟨h.star, h.vacuum, h.variation⟩, fun h => ⟨h.star, h.vacuum, h.variation⟩⟩

end LatticeDag.NameList

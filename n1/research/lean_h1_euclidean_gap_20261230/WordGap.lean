import DenseDecay
import XuGap.SectorWard

/-!
# Diagonal readings on individual compact field words

The continuum sector supplies cyclicity and vacuum uniqueness. Do not
assume decay on sums of words or move an unbounded operator through a
limit. The common rate gives all smaller positive invariant-mass bounds.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (Z : ContinuumSector S L ι)

/-- No mixed matrix elements. Each individual word has its own constant and
its own arbitrarily late good times. Only the exponent is common. -/
def ContinuumSector.wordDecay (e : ℝ) : Prop :=
  ∀ l : List (Z.fields.fields univ), ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    let v : H := Z.fields.word l
    let Ω : H := Z.fields.vacuum
    ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪Ω,v⟫_ℂ * ⟪v,Ω⟫_ℂ‖ ≤
      C * Real.exp (-e) ^ ((n+1)+(n+1))

theorem ContinuumSector.word_read {e : ℝ} :
    Z.wordDecay e ↔ S.denseRead (range fun l => (Z.fields.word l : H)) e := by
  have vac := S.vacuum_projection _ Z.fields.normalized Z.ground Z.unique
  constructor
  · intro h v hv
    obtain ⟨l,rfl⟩ := hv
    simpa only [vac, inner_smul_right] using h l
  · intro h l
    simpa only [vac, inner_smul_right] using h _ ⟨l,rfl⟩

theorem ContinuumSector.flat_of_wordDecay {e d : ℝ} (hd : 0 ≤ d) (hde : d < e)
    (h : Z.wordDecay e) : S.cut d = S.cut 0 := by
  have eq := S.equal_on_readings hd hde (Z.word_read.mp h)
  let T := (S.cut d - S.cut 0).toLinearMap
  have all : Submodule.span ℂ (range fun l => (Z.fields.word l : H)) ≤ LinearMap.ker T := by
    refine Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr ?_
    exact sub_eq_zero.mpr (eq hx)
  have extend : Set.EqOn (S.cut d) (S.cut 0)
      (↑(Submodule.span ℂ (range fun l => (Z.fields.word l : H))) : Set H) := by
    intro x hx
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (all hx))
  ext v
  exact extend.closure (S.cut d).continuous (S.cut 0).continuous (Z.fields.word_dense Z.cyclic v)

theorem ContinuumSector.word_iff_gap :
    (∃ e : ℝ, 0 < e ∧ Z.wordDecay e) ↔ ∃ e : ℝ, 0 < e ∧ S.cut e = S.cut 0 := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨d,hd,hde⟩ := exists_between he
    exact ⟨d,hd,Z.flat_of_wordDecay hd.le hde h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,Z.word_read.mpr (S.denseRead_of_flat h _)⟩

theorem ContinuumSector.mass_of_wordDecay {e d : ℝ} (hd : 0 < d) (hde : d < e)
    (h : Z.wordDecay e) :
    Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
    (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
    S.HP d = 0 ∧
    (∀ v : H, S.cut d v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
    LinearMap.range (S.cut d).toLinearMap =
      Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
    ∀ p ∈ jointSupport S.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  have flat := Z.flat_of_wordDecay hd.le hde h
  have hp : S.HP d = 0 := by
    have hp0 := S.HP_bound (e := 0) le_rfl
    have ident := S.cut_HP d d
    rw [min_self, flat, S.cut_HP, min_eq_left hd.le] at ident
    rw [← ident]
    exact norm_eq_zero.mp (le_antisymm hp0 (norm_nonneg _))
  obtain ⟨hr,hm⟩ := Z.vacuum_range_mass hd hp
  refine ⟨Z.ground_energy,Z.vacuum_susy,hp,?_,hr,?_⟩
  · intro v
    rw [flat, S.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p hv
  exact (hm p hv).imp_right fun m => ⟨(norm_nonneg _).trans (S.support_future p hv),m⟩

#print axioms XuGap.ContinuumSector.wordDecay
#print axioms XuGap.ContinuumSector.word_read
#print axioms XuGap.ContinuumSector.flat_of_wordDecay
#print axioms XuGap.ContinuumSector.word_iff_gap
#print axioms XuGap.ContinuumSector.mass_of_wordDecay
end XuGap

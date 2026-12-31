import ChargeLimit.ChamberMaps
import ChargeLimit.OneTable

/-! Finite readout is continuous and linear in the *joint* test.
No factorization in the labels, positivity of the weight, or lower
bound on the signed partition function is needed for this fact. -/
noncomputable section
open Paper Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered.Regulators
variable (L : Regulators) {k : ℕ}

def functional (l : Fin k → Paper.Field) (m : ℕ) : 𝓢(Points k,ℂ) →L[ℂ] ℂ where
  toFun f := L.correlation l f m
  map_add' f g := by
    simp only [correlation,latticeCorrelation,add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [correlation,latticeCorrelation,smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  cont := by
    unfold correlation latticeCorrelation
    apply continuous_finsetSum
    intro x _
    exact (continuous_const.mul (evaluateAt _).continuous).mul continuous_const

def restrict (l : Fin k → Paper.Field) (n m : ℕ) : LocalMap k n :=
  (L.functional l m).domRestrict (localTests k n)

lemma restrict_apply (l : Fin k → Paper.Field) (n m : ℕ) (f : localTests k n) :
    L.restrict l n m f = L.correlation l f.val m := rfl

structure Scaling : Prop where
  cutoff : IsCutoff L.c
  positive : ∀ m, 0 < L.a m
  spacing : Tendsto L.a atTop (𝓝 0)
  period : Tendsto (fun m => (L.N m : ℝ) * L.a m) atTop atTop
  coupling : Tendsto L.β atTop atTop
  parity : ∀ m l a, ¬ (l.fermionic ↔ a.fermionic) → L.Z m l a = 0

def Bounded : Prop := ∀ {k} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)),
  TimeOrdered f → ∃ C : ℝ, ∀ m, ‖L.correlation l f m‖ ≤ C

def SampleBounds : Prop := ∀ {k} (l : Fin k → Paper.Field) n, SampleBound (L.restrict l n)

theorem bounds_iff : L.Bounded ↔ L.SampleBounds := by
  constructor
  · intro h k l n
    exact sampleBound_iff.mpr fun f => h l _ (local_order f)
  intro h k l f hf
  obtain ⟨n,hn⟩ := order_iff_local.mp hf
  exact sampleBound_iff.mp (h l n) ⟨f,hn⟩

variable {L}

lemma Converges.scaling (h : L.Converges) : L.Scaling :=
  ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity⟩

lemma Converges.bounded (h : L.Converges) : L.Bounded := by
  intro k l f hf
  obtain ⟨C,hC⟩ := (h.cauchy l f hf).isBounded_range.exists_norm_le
  exact ⟨C,fun m => hC _ (Set.mem_range_self m)⟩

end ChargeLimit.Ordered.Regulators

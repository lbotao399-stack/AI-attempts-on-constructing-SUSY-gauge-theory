import ChargeLimit.AverageShift
import ChargeLimit.AggregateEnergy

/-! Only moments on compact words enter here. Forward transfer of
the local equations uses order at most six. For the reverse direction
the outside words may have any finite length. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment
open GNS Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
  {T : QuantumTheory} {W : SectorBase T} {n : ℕ} {A : Family}

def Aggregate (P : Measure S) (R : S → QuantumTheory) (T : QuantumTheory) : Prop :=
  ∀ d, Represents P R d (value T)

lemma value_word (V : Kinematics T) (u : Word) :
    value T (fun T => product T u) = vacuumNumber V u := value_eq V _

theorem aggregate_of_mean (W : SectorBase T) (hR : ∀ s, IsWightman (R s))
    (h : WordMean P (fun s => vacuumNumber (kin (hR s))) (vacuumNumber (kinBase W))) :
    Aggregate P R T := by
  have he (u : Word) :
      MeanValue P (fun s => value (R s) (fun T => product T u)) (value T (fun T => product T u)) :=
    by
      have hv (s : S) := value_word (kin (hR s)) u
      simp only [hv,value_word (kinBase W)]
      exact h u
  exact fun _ => (represents_iff (fun u _ _ => (he u).integrable)).mpr
    (fun u _ _ => (he u).mean.symm)

theorem Represents.restrict (W : SectorBase T) (h : Represents P R n (value T)) :
    Represents P R n (value (CoreDomain.model (kinBase W))) := by
  let V := kinBase W
  let U := kinBase (CoreDomain.prior V W)
  apply (represents_iff h.raw).mpr
  intro w hw hl
  rw [← h.average (word hw hl),value_eq U,value_eq V]
  exact congrArg (fun v : T.domain => ⟪T.vacuum,(v:T.H)⟫_ℂ)
    (CoreDomain.incl_product V w (vacuum U))

theorem Aggregate.zero (h : Aggregate P R T) (D : WordCore W)
    (ha : A ∈ words n) (hz : ∀ᵐ s ∂P, A (R s) = 0) : A T = 0 := by
  apply compact_operator D (mate_adj ha (kinBase W))
  intro u v hu hv
  let U : Family := fun T => product T u
  let V : Family := fun T => product T v
  have hl : U ∈ words u.length := word hu le_rfl
  have hr : V ∈ words v.length := word hv le_rfl
  have he := (h _).of_zero (mul (mate_mem hl) (mul ha hr)) (by
    filter_upwards [hz] with s hs
    rw [Pi.mul_apply,Pi.mul_apply,hs,zero_mul,mul_zero])
  rw [gram_formula hl _ (kinBase W)] at he
  exact he

theorem Represents.transfer (h : Represents P R 6 (value T))
    (hR : ∀ᵐ s ∂P, IsWightman (R s)) {p : Bool}
    (ha : Form n p A) (hn : n ≤ 3) (hz : A T = 0) :
    ∀ᵐ s ∂P, A (R s) = 0 := by
  apply h.separating hR ha (Nat.add_le_add hn hn)
  intro u _ _
  by_cases V : Kinematics T
  · rw [value_eq V,Pi.mul_apply,hz,mul_zero]
    simp
  simp [value,V]

end ChargeLimit.Physical.Moment

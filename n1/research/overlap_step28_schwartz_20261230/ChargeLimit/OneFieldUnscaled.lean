import ChargeLimit.OneFieldBudget
import ChargeLimit.TwoFit

/-! The mixed and divergence equations already give the full spectral condition at an arbitrary transformation coefficient. This permits a later proof that the coefficient cannot collapse. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

lemma residuals (W : SectorBase T) (h : LocalEquations T z y w)
    (n : ℕ) (f : Test) (hf : f ∈ Physical.supported n) (s : Slot) (u v : T.domain) :
    residual u v n f z y w 1 s = 0 := by
  rw [Moment.operator_value W _ _ n (Physical.supported.compact hf),h n f hf s]
  simp [element]

theorem cone (D : WordCore W) (ht : Ward.vacuumTest (vacuumNumber (kinBase W)) z y = 0)
    (h : LocalEquations T z y w) : ConeTests (kinBase W) z y := by
  let V := kinBase W
  have hd : DivergenceTest V z y := by
    intro α f hf u v _ _
    obtain ⟨n,hn⟩ := Physical.supported.exists hf
    exact residuals W h n f hn (.div α) (vec V u) (vec V v)
  refine ⟨hd,(Ward.vacuum_eval _ _ _).symm.trans ht,fun α β => ?_⟩
  let c := (divergence_iff D).mp hd
  apply (finite_cross_iff V c α β).mp
  intro n b f hf u v _ _
  have he := residuals W h n f hf (.mixed α β b) (vec V u) (vec V v)
  rw [Physical.residual,one_mul] at he
  exact sub_eq_zero.mp he

theorem automatic (B : TestFamily) (W : IsWightman T) (hi : Physical.Connected (kin W))
    (h : LocalEquations T z y w) : w ≠ 0 := by
  apply B.automatic_two W hi (z:=z) (y:=y)
  apply (B.physical_equations _ _ _ _).mp
  intro q
  exact residuals (base W) h q.1.1 q.1.2.1 (B.inside _ q.1.2.1.property) q.2 _ _

end ChargeLimit.OneField

import SelectedSector.OddLaw

/-! No parity for a charge is used in proving the two operator
identities. Totality is Hilbert totality, with no graph-density
hypothesis for the algebra of compact smearings. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}
variable [CompleteSpace H] {ι : Type}

theorem sign_pair (Γ : Grading D) {Q B : Module.End ℂ D}
    (hq : ∀ x y, ⟪Q x,y⟫_ℂ = ⟪x,B y⟫_ℂ) (x y : D) :
    ⟪(Q * Γ.core + Γ.core * Q) x,y⟫_ℂ = ⟪x,(B * Γ.core + Γ.core * B) y⟫_ℂ := by
  simp only [LinearMap.add_apply,Module.End.mul_apply,inner_add_left,inner_add_right,
    hq,sign_formal]
  exact add_comm _ _

theorem odd_dense {A : ι → Module.End ℂ D} {p : ι → Bool} {Ω : D}
    (Γ : Grading D) (hΩ : Γ.core Ω = Ω) (r : ℕ → List ι)
    (hd : Dense (↑(Submodule.span ℂ (range (fun n => (chain A Ω (r n):H)))) : Set H))
    {Q B : Module.End ℂ D} (hq : ∀ x y, ⟪Q x,y⟫_ℂ = ⟪x,B y⟫_ℂ) (hQ : Q Ω = 0)
    (hA : ∀ i, Signed Γ.core (A i) (p i))
    (hY : ∀ i, Signed Γ.core (gradedDiff Q (A i) (p i)) (!(p i))) :
    Q * Γ.core = -(Γ.core * Q) ∧ B * Γ.core = -(Γ.core * B) := by
  have h (l : List ι) : (Q * Γ.core + Γ.core * Q) (chain A Ω l) = 0 :=
    chain_zero _ (by simp only [LinearMap.add_apply,Module.End.mul_apply,hΩ,hQ,map_zero,zero_add])
      (fun i => (hA i).commute (hY i)) _
  have he (y : D) : (B * Γ.core + Γ.core * B) y = 0 := by
    apply Subtype.ext
    apply hd.eq_zero_of_inner_right (𝕜:=ℂ)
    rintro ⟨x,hx⟩
    change x ∈ Submodule.span ℂ (range (fun n => (chain A Ω (r n):H))) at hx
    change ⟪x,((B * Γ.core + Γ.core * B) y:H)⟫_ℂ = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      change ⟪chain A Ω (r n),(B * Γ.core + Γ.core * B) y⟫_ℂ = 0
      rw [←sign_pair Γ hq,h,inner_zero_left]
    | zero => rw [inner_zero_left]
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
    | smul z x _ hx => rw [inner_smul_left,hx,mul_zero]
  refine ⟨eq_neg_of_add_eq_zero_left ?_,eq_neg_of_add_eq_zero_left (LinearMap.ext he)⟩
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [sign_pair Γ hq,he,LinearMap.zero_apply,inner_zero_left,inner_zero_right]

#print axioms XuGap.SelectedSector.sign_pair
#print axioms XuGap.SelectedSector.odd_dense
end XuGap.SelectedSector

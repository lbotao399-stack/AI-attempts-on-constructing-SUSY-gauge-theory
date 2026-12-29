import ExteriorRead.Pair
import ExteriorRead.Parallel
import ExteriorRead.One

/-! Both endpoint statements on one draw. The lists are resolved
by whole spectral heights before the sum of norms is taken. -/

namespace ExteriorRead
open Matrix
variable {ι α β κ E F : Type} [DecidableEq ι] [DecidableEq β]
    [Fintype ι] [Fintype α] [Fintype β] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ξ : E}

/-- A projection is not modified after the choice of the two height cells.
Only contractivity and the weight of the uncut vector are needed. -/
noncomputable def two (L : Paired ι ξ) (u v : κ → ι → ℂ)
    (b : κ → κ → ℂ) (P : E →ₗ[ℂ] F) : ℝ :=
  ∑ i, ∑ j, ‖P (b i j • ξ + L.bare (u i) (L.bare (v j) ξ))‖

theorem on_pair (V : Matrix α ι ℂ) (B : Matrix ι β ℂ) (K J : Matrix β β ℂ)
    (L : Paired ι ξ) {R T m o : ℝ} (M : Frame κ β R) (G : Frame κ β T)
    (u v : κ → ι → ℂ) (b : κ → κ → ℂ) (P : E →ₗ[ℂ] F)
    (hp : ∀ t, ‖P t‖ ≤ ‖t‖) (hz : 0 < ‖ξ‖) (ho : ‖P ξ‖ ≤ o)
    (hr : 0 ≤ R) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (hk : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ)) (hj : J * Jᴴ = 1)
    (S : Split V (V*(B*K*Bᴴ)) (Fintype.card ι) ‖ξ‖ o)
    (A : L.Evaluation M G u v m)
    (hl : ∀ i, ‖L.bare (u i) ξ‖ = ‖col (V*(B*K*J)) M i‖)
    (hg : ∀ j, ‖L.bare (v j) ξ‖ = ‖col (V*(B*K*J)) G j‖)
    (hd : ∀ i j, i ≠ j → b i j = 0) (hb : ∀ i, m * ‖b i i‖ ≤ M.r i * G.r i) :
    m * two L u v b P ≤ (3*(Fintype.card ι : ℝ)+1)*(R*T)*o := by
  have hv := uncut_price V B K J hk hj S (Nat.cast_nonneg _) hz.le ((norm_nonneg _).trans ho)
  have hq := L.scalar_total M G u v b hr ht hm A hd hb
  unfold two
  simp only [L.with_direct]
  apply pair_price (V*(B*K*J)) M G (fun i => L.creator (L.normalize (u i)))
    (fun j => L.bare (v j) ξ) _ P hp _ hg hr ht hm hz ho hv hq
  intro i
  rw [← L.bare_one, hl]

end ExteriorRead

#print axioms ExteriorRead.two
#print axioms ExteriorRead.on_pair

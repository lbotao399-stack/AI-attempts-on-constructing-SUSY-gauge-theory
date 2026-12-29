import XuGap.ActualU03TrajectoryPacket948

/-! One actual fit is real by conjugation of the same holomorphic
trial update and uniqueness, not an independent real equation. -/
noncomputable section
namespace XuGap.ActualU03FitReality948
open scoped BigOperators
open Set
open XuGap.ActualU03FixedTrajectory948

def conjugate {N:ℕ} (b:Trial N):Trial N := fun s=>star (b s)

theorem conjugate_box {N:ℕ} (c b:Trial N) (r:Fin (N+1)→ℝ)
    (hc:conjugate c=c) (hb:b∈box c r):conjugate b∈box c r := by
  intro s
  have hcs:=congrFun hc s
  change star (c s)=c s at hcs
  change ‖star (b s)-c s‖≤r s
  rw [←hcs,←star_sub,norm_star]
  exact hb s

theorem conjugate_phi {N:ℕ} (c b:Trial N) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (hc:conjugate c=c) (hδ:star δ=δ)
    (hΔ:∀ b j,Δ (conjugate b) j=star (Δ b j)):
    phi c δ Δ (conjugate b)=conjugate (phi c δ Δ b) := by
  funext s
  have hcs:=congrFun hc s
  change star (c s)=c s at hcs
  simp [phi,conjugate,hΔ,star_add,star_sum,hcs,hδ]

theorem unique_fit_real {N:ℕ} (c b:Trial N) (r:Fin (N+1)→ℝ)
    (δ:ℂ) (Δ:Trial N→ℕ→ℂ) (hc:conjugate c=c) (hδ:star δ=δ)
    (hΔ:∀ b j,Δ (conjugate b) j=star (Δ b j))
    (hb:b∈box c r) (hfit:phi c δ Δ b=b)
    (huniq:∀ v,v∈box c r → phi c δ Δ v=v→v=b) :
    ∀ s,(b s).im=0 := by
  have he : phi c δ Δ (conjugate b)=conjugate b:=by rw [conjugate_phi c b δ Δ hc hδ hΔ,hfit]
  have h:=huniq (conjugate b) (conjugate_box c b r hc hb) he
  intro s
  have hs:=congrArg Complex.im (congrFun h s)
  change -(b s).im=(b s).im at hs
  linarith

end XuGap.ActualU03FitReality948
end
#print axioms XuGap.ActualU03FitReality948.conjugate_phi
#print axioms XuGap.ActualU03FitReality948.unique_fit_real

import RatioWords.Matching

/-! Physical period-independent scalar inputs to (10.27). Every full chain and its principal endpoint law use the same selected Gram. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate roster radius absolute distance)
open ActiveLaw (Integrated exponent fill)
open WindowLog (mean energy Expansion)
open WindowJets (Family Spectral discrepancy)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t r T ρ μ M : ℝ} (hr : 0 ≤ r)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
  {U : X → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
  {E : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
  (p : Family 0 u t 0 (distance l m (AxialCopies.center l)) ρ μ M M U E)
  (eq : U u = fullSelectedGram W Y)
  (hT : 0 ≤ T) (src : ∀ i, ‖fullSelectedSource W Y i‖ ≤ t*T)

def Prepared (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (t T ρ μ M : ℝ) {r : ℝ} (hr : 0 ≤ r) : Prop :=
  let A := fullSelectedGram W Y
  let j := fullSelectedSource W Y
  let O := roster l m r hr
  let σ := PhysicalWindows.decay ρ μ M M
  let S := PhysicalWindows.total l (σ/2)
  let B := M*discrepancy σ (r/25) M (absolute l ρ μ M)
  let K := absolute l ρ μ M + 1/(2*M)
  Expansion W Y ρ μ M hr ∧ Integrated W Y O ∧ Matching W Y O ∧
    Marginal A O M K ∧ Entries A O j (distance l m (AxialCopies.center l)) σ M B (t*(B*T)) ∧
    ∀ β g, Reserve β g S M B (t*(B*T)) K →
      ∀ {J Γ : Type} [Fintype J] [DecidableEq J] [Fintype Γ]
        (loc : J ↪ Coordinate (l*m)) (lab : Γ ↪ RatioLabel (Coordinate (l*m)) J),
        Joint A O j β g loc lab K

include p eq hT src in
theorem prepare (w : radius l ρ μ M ≤ r) : Prepared W Y t T ρ μ M hr := by
  have z := PhysicalWindows.locality l m (AxialCopies.center l)
    p.spec.positive p.spec.gap p.spec.high p.spec.size (PhysicalWindows.threshold_le w)
  have a := WindowLog.expansion W Y hr p eq w
  have m₀ := matching W Y hr a
  have v := entries p z hT src
  have c := marginal p z (PhysicalWindows.margin p.spec w)
  rw [eq] at v c
  refine ⟨a,m₀.1,m₀.2,c,v,?_⟩
  intro β g reserve J Γ _ _ _ loc lab
  exact joint_of_small lab c (small lab p.spec.geometry (PhysicalWindows.total_nn _ _)
    (PhysicalWindows.volume _ (half_pos z.pos)) v reserve)

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.Prepared
#print axioms XuGap.RatioWords.prepare

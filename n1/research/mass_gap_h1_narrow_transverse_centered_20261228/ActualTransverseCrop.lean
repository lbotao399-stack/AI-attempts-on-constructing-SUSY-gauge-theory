import XuGap.ActualOriginalChargeInterval
import XuGap.MomentumMesh
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open scoped InnerProductSpace
namespace XuGap
def actualTransverseCropSymbol (E:ℝ) (hE:0≤E) (a b c d:ℝ) (p:FourMomentum):ℂ:=
  energySymbol E p*actualScalarIntervalSymbol (actualCutCoord E hE 1) a b p*
    actualScalarIntervalSymbol (actualCutCoord E hE 2) c d p
theorem actualTransverseCrop_bounded (E:ℝ) (hE:0≤E) (a b c d:ℝ):
    BoundedSymbol (actualTransverseCropSymbol E hE a b c d):=
  ((energySymbol_bounded E).product (actualScalarInterval_bounded _ (actualCutCoord_measurable E hE 1) a b)).product
    (actualScalarInterval_bounded _ (actualCutCoord_measurable E hE 2) c d)
theorem actualTransverseCrop_nonzero (E:ℝ) (hE:0≤E) (a b c d:ℝ) (p:FourMomentum)
    (hf:‖p.2‖≤p.1) (h:actualTransverseCropSymbol E hE a b c d p≠0):
    p.1≤E ∧ a≤jointVector p 1 ∧ jointVector p 1≤b ∧ c≤jointVector p 2 ∧ jointVector p 2≤d:=by
  unfold actualTransverseCropSymbol at h
  have h1:p.1≤E:=by
    by_contra hh
    exact h (by simp [energySymbol,hh])
  have h2:a≤(actualCutCoord E hE 1 p:ℝ)∧(actualCutCoord E hE 1 p:ℝ)≤b:=by
    by_contra hh
    exact h (by simp [actualScalarIntervalSymbol,hh])
  have h3:c≤(actualCutCoord E hE 2 p:ℝ)∧(actualCutCoord E hE 2 p:ℝ)≤d:=by
    by_contra hh
    exact h (by simp [actualScalarIntervalSymbol,hh])
  have hc1:(actualCutCoord E hE 1 p:ℝ)=jointVector p 1:=by
    simp only [actualCutCoord,momentumSymbol,if_pos (show ‖p.2‖≤p.1∧p.1≤E from ⟨hf,h1⟩),Complex.ofReal_re]
    change component (Fin.succ (0:Fin 3)) p=jointVector p 1
    rw [component_succ]
    rfl
  have hc2:(actualCutCoord E hE 2 p:ℝ)=jointVector p 2:=by
    simp only [actualCutCoord,momentumSymbol,if_pos (show ‖p.2‖≤p.1∧p.1≤E from ⟨hf,h1⟩),Complex.ofReal_re]
    change component (Fin.succ (1:Fin 3)) p=jointVector p 2
    rw [component_succ]
    rfl
  rw [hc1] at h2
  rw [hc2] at h3
  exact ⟨h1,h2.1,h2.2,h3.1,h3.2⟩

theorem actualTransverseCrop_span (E:ℝ) (hE:0≤E) {a b c d δ:ℝ}
    (h1:b-a≤δ) (h2:d-c≤δ)
    (p q:FourMomentum) (hp:‖p.2‖≤p.1) (hq:‖q.2‖≤q.1)
    (hfp:actualTransverseCropSymbol E hE a b c d p≠0)
    (hfq:actualTransverseCropSymbol E hE a b c d q≠0):
    |(jointVector p-jointVector q) 1|≤δ ∧ |(jointVector p-jointVector q) 2|≤δ:=by
  obtain ⟨_,pa,pb,pc,pd⟩:=actualTransverseCrop_nonzero E hE a b c d p hp hfp
  obtain ⟨_,qa,qb,qc,qd⟩:=actualTransverseCrop_nonzero E hE a b c d q hq hfq
  rw [PiLp.sub_apply,PiLp.sub_apply]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)
theorem actualTransverseCrop_inside (E:ℝ) (hE:0≤E) (a b c d:ℝ):
    S.cut E*S.read (actualTransverseCropSymbol E hE a b c d)=S.read (actualTransverseCropSymbol E hE a b c d):=by
  unfold JointSpectrum.cut
  rw [←S.mul (energySymbol_bounded _) (actualTransverseCrop_bounded E hE a b c d)]
  congr 1
  funext p
  by_cases h:p.1≤E <;> simp [actualTransverseCropSymbol,energySymbol,h]

theorem actualTransverseCrop_contract (E:ℝ) (hE:0≤E) (a b c d:ℝ):
    ‖S.read (actualTransverseCropSymbol E hE a b c d)‖≤1:=by
  apply S.cost (actualTransverseCrop_bounded E hE a b c d) 1
  intro p
  unfold actualTransverseCropSymbol actualScalarIntervalSymbol energySymbol
  split_ifs <;> simp

theorem actualTransverseCrop_hermitian (E:ℝ) (hE:0≤E) (a b c d:ℝ) (x y:H):
    ⟪S.read (actualTransverseCropSymbol E hE a b c d) x,y⟫_ℂ=
    ⟪x,S.read (actualTransverseCropSymbol E hE a b c d) y⟫_ℂ:=by
  rw [S.starLaw (actualTransverseCrop_bounded E hE a b c d)]
  have hstar:(fun p=>star (actualTransverseCropSymbol E hE a b c d p))=actualTransverseCropSymbol E hE a b c d:=by
    funext p
    unfold actualTransverseCropSymbol actualScalarIntervalSymbol energySymbol
    split_ifs <;> simp
  rw [hstar]

#print axioms XuGap.actualTransverseCrop_bounded
#print axioms XuGap.actualTransverseCrop_nonzero
#print axioms XuGap.actualTransverseCrop_span
#print axioms XuGap.actualTransverseCrop_inside
#print axioms XuGap.actualTransverseCrop_contract
#print axioms XuGap.actualTransverseCrop_hermitian
end XuGap

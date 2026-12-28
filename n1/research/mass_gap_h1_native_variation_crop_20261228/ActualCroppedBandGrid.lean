import XuGap.PhysicalBand
import XuGap.ActualSupportedWavePlateau
noncomputable section
open Filter Topology Set MeasureTheory Metric
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
  {E:ℝ} (b:BandGrid E) {f:FourMomentum→ℂ} (hf:BoundedSymbol f)
include hf in
theorem actualBandGrid_cell_support (n:ℕ) (i:(b.q n).range)
    (h:S.read (cellSymbol (b.q n) E i)*S.read f≠0):
    ∃ p, ‖p.2‖≤p.1 ∧ p.1≤E ∧ f p≠0 ∧ b.q n p=i.val :=by
  by_contra! hn
  apply h
  rw [←S.mul (cell_bounded _ _ _) hf]
  rw [←S.zero]
  apply S.congr ((cell_bounded (b.q n) E i).product hf) ⟨measurable_const,0,fun _=>by simp⟩
  intro p hp
  by_cases hE:p.1≤E
  · by_cases hq:b.q n p=i.val
    · have h0:f p=0:=by
        by_contra h'
        exact hn p hp hE h' hq
      simp [h0]
    · simp [cellSymbol,spectralEvent,hq]
  · simp [cellSymbol,energySymbol,hE]

include hf in
theorem actualBandGrid_cropped_pair (Y:H→L[ℂ] H) (n:ℕ) (i:b.pairs n)
    (h:b.coeff S (S.read f*Y*S.read f) n i≠0):
    ∃ p q:FourMomentum, ‖p.2‖≤p.1 ∧ p.1≤E ∧ f p≠0 ∧
      ‖q.2‖≤q.1 ∧ q.1≤E ∧ f q≠0 ∧
      ‖b.freq 1 n i-(jointVector p-jointVector q)‖≤4/(1+(n:ℝ)) :=by
  have h1:S.read (cellSymbol (b.q n) E i.1)*S.read f≠0:=by
    intro h0
    apply h
    unfold BandGrid.coeff
    simp only [←mul_assoc,h0,zero_mul]
  have hr:S.read f*S.read (cellSymbol (b.q n) E i.2)≠0:=by
    intro h0
    apply h
    unfold BandGrid.coeff
    simp only [mul_assoc,h0,mul_zero]
  have h2:S.read (cellSymbol (b.q n) E i.2)*S.read f≠0:=by
    intro h0
    apply hr
    rw [←S.mul hf (cell_bounded _ _ _),show (fun p=>f p*cellSymbol (b.q n) E i.2 p)=
      (fun p=>cellSymbol (b.q n) E i.2 p*f p) from funext fun _=>mul_comm _ _,S.mul (cell_bounded _ _ _) hf,h0]
  obtain ⟨p,hp,hpE,hpf,hpi⟩:=actualBandGrid_cell_support S b hf n i.1 h1
  obtain ⟨q,hq,hqE,hqf,hqi⟩:=actualBandGrid_cell_support S b hf n i.2 h2
  refine ⟨p,q,hp,hpE,hpf,hq,hqE,hqf,?_⟩
  have hpmesh:=b.dist_le n p (mesh_ball hp hpE)
  have hqmesh:=b.dist_le n q (mesh_ball hq hqE)
  rw [hpi,dist_comm,dist_eq_norm] at hpmesh
  rw [hqi,dist_comm,dist_eq_norm] at hqmesh
  have hp' := (jointVector_norm (i.1.val-p)).trans (mul_le_mul_of_nonneg_left hpmesh (by norm_num))
  have hq' := (jointVector_norm (i.2.val-q)).trans (mul_le_mul_of_nonneg_left hqmesh (by norm_num))
  rw [map_sub] at hp' hq'
  unfold BandGrid.freq
  rw [one_smul,one_smul,show jointVector i.1.val-jointVector i.2.val-(jointVector p-jointVector q)=
    (jointVector i.1.val-jointVector p)-(jointVector i.2.val-jointVector q) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hp' hq').trans_eq (by ring_nf))

include hf in
theorem actualBandGrid_cropped_wave (Y:H→L[ℂ] H) (n i:ℕ)
    (h:(b.waves S (S.read f*Y*S.read f) 1).coeff n i≠0):
    ∃ p q:FourMomentum, ‖p.2‖≤p.1 ∧ p.1≤E ∧ f p≠0 ∧
      ‖q.2‖≤q.1 ∧ q.1≤E ∧ f q≠0 ∧
      ‖(b.waves S (S.read f*Y*S.read f) 1).freq n i-(jointVector p-jointVector q)‖≤4/(1+(n:ℝ)) :=by
  have hi:i<Fintype.card (b.pairs n):=by
    by_contra h'
    apply h
    change (if hh:i<Fintype.card (b.pairs n) then b.coeff S (S.read f*Y*S.read f) n ((Fintype.equivFin (b.pairs n)).symm ⟨i,hh⟩) else 0)=0
    rw [dif_neg h']
  change (if hh:i<Fintype.card (b.pairs n) then b.coeff S (S.read f*Y*S.read f) n ((Fintype.equivFin (b.pairs n)).symm ⟨i,hh⟩) else 0)≠0 at h
  rw [dif_pos hi] at h
  change ∃ p q:FourMomentum, ‖p.2‖≤p.1 ∧ p.1≤E ∧ f p≠0 ∧
    ‖q.2‖≤q.1 ∧ q.1≤E ∧ f q≠0 ∧
    ‖(if hh:i<Fintype.card (b.pairs n) then b.freq 1 n ((Fintype.equivFin (b.pairs n)).symm ⟨i,hh⟩) else 0)-(jointVector p-jointVector q)‖≤4/(1+(n:ℝ))
  rw [dif_pos hi]
  exact actualBandGrid_cropped_pair S b hf Y n _ h

#print axioms XuGap.actualBandGrid_cell_support
#print axioms XuGap.actualBandGrid_cropped_pair
#print axioms XuGap.actualBandGrid_cropped_wave
end XuGap

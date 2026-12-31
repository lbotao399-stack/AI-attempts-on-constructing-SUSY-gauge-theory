import ChargeLimit.AnchorCalibration
import ChargeLimit.IntrinsicFixed

/-! Divergence of the pure second column and the bilinear response are both detected inside the original test family on every successful sector. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {T : QuantumTheory} {B : TestFamily} {m : Word → ℂ}

theorem visible_sector (W : IsWightman T) (A : Supersymmetry T) (hi : Interacting T)
    (B : TestFamily) : ∃ p : Port B, p.Visible (vacuumNumber (kin W)) := by
  obtain ⟨α,n,f,hf⟩ := Born.response_countable W (connected_of_interacting _ hi) A B
  have hd : ∃ (k : ℕ) (g : ↥(B.atRadius k)) (β : Fin 4),
      (divCurrent T 0 1 β g (vacuum (kin W)) : T.H) ≠ 0 := by
    by_contra! h
    apply Anomaly.nonconservation W A hi
    apply (LatticeWard.character B W _ _).mp
    intro k g β _
    rw [LatticeWard.square_eq _ W,h k g β,inner_zero_left]
  obtain ⟨k,g,β,hg⟩ := hd
  let p : Port B := ⟨⟨k,g,β⟩,⟨n,f,α⟩⟩
  exact ⟨p,(p.visible_iff (base W)).mpr ⟨hg,fun he => hf (Subtype.ext he)⟩⟩

theorem visible (h : Flat B m) : ∃ p : Port B, p.Visible m := by
  obtain ⟨hl,he,hr,z,y,w,ha⟩ := h
  have hw := (finite_iff hl B).mp ha
  have hm : MomentAxioms m := ⟨hw.spectral hl,he⟩
  obtain ⟨hd,hf⟩ := hm.reconstruct
  rw [← hf] at hw hr ⊢
  obtain ⟨T,W,⟨A,_⟩,ht⟩ := (charged_iff _).mp ⟨hd,hw⟩
  have hi := (interacting_iff_two W A).mpr ((moment_of_agrees W ht) ▸ hr)
  rw [moment_of_agrees W ht]
  exact visible_sector W A hi B

lemma probes_zero {z y w : ℂ} (h : Algebra B m z y w) (p : Port B) : p.Solves m ![z,y,w] :=
  fun i => (all_iff.mpr h).2 (p.probe i)

theorem exists_signal (h : Flat B m) : ∃ p : Port B, p.Signal (Screen.clip m) := by
  obtain ⟨p,hp⟩ := visible h
  obtain ⟨hl,_,_,z,y,w,ha⟩ := h
  have hs : p.Solves (Screen.clip m) ![z,y,w] := probes_zero ha p
  refine ⟨p,(p.signal_congr (Screen.clip_eq _)).mpr ?_⟩
  have hh : p.Solves m ![z,y,w] := (p.solves_congr (Screen.clip_eq m)).mp hs
  exact p.signal (u:=![z,y,w]) hl hp hh ha.2.1

end ChargeLimit.Stability

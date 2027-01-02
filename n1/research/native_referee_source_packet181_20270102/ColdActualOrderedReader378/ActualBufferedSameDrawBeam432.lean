import YM.CF.Scree.Tune
import ActualBufferedAESameDrawRelay432
import ActualPaperNativeOriginalAEBalance432
/-! Literal empty-mark beam from the exact same forest-carrier
projected physical read (actual carrier is not an alternate field).
This eliminates the AE normalization beam callback using f=1. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.CF.Vault YM.CF.Buffered YM.CF.Buffered.Advance YM.Tree YM.Lattice YM.RG YM.Wilson YM.Push.SectorMeasure MeasureTheory Matrix Function
open scoped Classical BigOperators InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
local instance (N:Side):MeasurableSpace (Phys N→L[ℂ]ℂ):=borel _
local instance (N:Side):BorelSpace (Phys N→L[ℂ]ℂ):=⟨rfl⟩
variable {M H B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{G:Ratio (Scree.mid M B) (Scree.mid H B)}
local notation "Nc"=>Scree.mid M B
local notation "Nf"=>Scree.mid H B
variable {R:GramM (Scree.mid M B)}{A:Loom (Scree.mid M B)}{X:GramM (Scree.mid H B)}{A':Loom (Scree.mid H B)}{T:StepData (More (Scree.mid M B)) (More (Scree.mid H B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
theorem actualBufferedSameDrawBeam432
    (hQ:star Q=Q)(hw:Odd G.count.val)(hG:G.count=L)(hP:P.roundZ≤(Nc).val)(he:0<e)
    (hTrial:∀(F:Forest (ratio G))(V:Orbit Nc)(W:Orbit Nf),JointB G (seine G F q d (A' W) (A V),A V) e)
    (V:Orbit Nc)(W:Orbit Nf):
    inner ℂ (mateK Nc) (integrated P A X A' G T q d Q V W)=
      T.density X.beta W.1 V.1 • inner ℂ (mateK Nf) (denZ X P A' W):=by
  letI :Nonempty (Forest (ratio G)):=Tree.select (ratio G) hw
  have hF(F:Forest (ratio G)):
      inner ℂ (mateK Nc) (carrier P A X A' G T q d Q F V W)=
      T.density X.beta W.1 V.1 • inner ℂ (mateK Nf) (denZ X P A' W):=by
    have hh:=actualBufferedCarrierProjected432 (M:=M) (H:=H) (B:=B) (L:=L) (j:=j)
      P G A X A' T q d Q hQ hw hG hP he F V W (hTrial F V W)
      (A:=(1:FC (Single Nc))) (S:=Finset.univ) (b:=false) (Reed.Fine.one)
    dsimp only at hh
    rw [act_one,sub_one,act_one] at hh
    exact hh
  change beamL Nc (integrated P A X A' G T q d Q V W)=_
  unfold integrated
  rw [map_smul,map_sum]
  have hF' (F:Forest (ratio G)):
      beamL Nc (carrier P A X A' G T q d Q F V W)=
      T.density X.beta W.1 V.1 • inner ℂ (mateK Nf) (denZ X P A' W):=hF F
  rw [Finset.sum_congr rfl (fun F _=>hF' F),Finset.sum_const,Finset.card_univ]
  simp only [nsmul_eq_mul,Complex.real_smul,Complex.ofReal_natCast,Complex.ofReal_inv]
  rw [←mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast (Fintype.card_ne_zero (α:=Forest (ratio G)))
end
end Paper
#print axioms Paper.actualBufferedSameDrawBeam432

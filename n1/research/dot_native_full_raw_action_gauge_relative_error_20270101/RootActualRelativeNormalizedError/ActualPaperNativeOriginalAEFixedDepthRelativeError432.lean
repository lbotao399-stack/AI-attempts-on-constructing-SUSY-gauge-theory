import ActualPaperNativeOriginalAEReferenceFloorSequence432
import ActualPaperNativeOriginalCompensatedRelativeError432

/-! Fixed-depth original relative error. The actual AE reference floor is used only to ensure the original compensated denominator is nonzero; relative fitted discrepancies retain the pressure-independent error constant. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory Filter
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {M:ℕ→ℕ→Side}
variable (P:ℕ→Grasp Y B e)
variable (R:∀ n i,GramM (Scree.mid (M n i) B))(A:∀ n i,Loom (Scree.mid (M n i) B))

variable (G:∀n i,Ratio (Scree.mid (M n i) B) (Scree.mid (M n (i+1)) B))
variable (T:∀n i,StepData (More (Scree.mid (M n i) B)) (More (Scree.mid (M n (i+1)) B)))
variable (q:ℕ→ℕ→YM.Push.SectorMeasure.Chi)(d:ℕ→ℕ→ℝ)(Q:ℕ→ℕ→Op SU.Slot)
theorem actualPaperNativeOriginalAEFixedDepthRelativeError432
    (k:ℕ)(cost:ℕ→ℝ)(Δ:ℝ)(hΔ:0<Δ)
    (hlim:Tendsto (fun n=>actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) 0)
      atTop (𝓝 (Δ:ℂ)))
    (hK:∀ᶠ n in atTop,∀i<k,(T n i).IsKernel (R n (i+1)).beta group)
    (ht:∀ᶠ n in atTop,∀i<k,Integrable (fun X:Orbit (Scree.mid (M n i) B)×Orbit (Scree.mid (M n (i+1)) B)=>
      integrated (P n) (A n i) (R n (i+1)) (A n (i+1)) (G n i) (T n i) (q n i) (d n i) (Q n i) X.1 X.2)
      ((Scree.city (Scree.mid (M n i) B)).prod (Scree.city (Scree.mid (M n (i+1)) B))))
    (hOut:∀ᶠ n in atTop,∀i<k,∀ᵐV:Orbit (Scree.mid (M n i) B)∂Scree.city (Scree.mid (M n i) B),
      Scree.stove (P n) (A n i) (R n (i+1)) (A n (i+1)) (G n i) (T n i) (q n i) (d n i) (Q n i) V=
        denZ (R n i) (P n) (A n i) V)
    (hBeam:∀ᶠ n in atTop,∀i<k,∀V:Orbit (Scree.mid (M n i) B),∀W:Orbit (Scree.mid (M n (i+1)) B),
      inner ℂ (mateK (Scree.mid (M n i) B))
        (integrated (P n) (A n i) (R n (i+1)) (A n (i+1)) (G n i) (T n i) (q n i) (d n i) (Q n i) V W)=
        (T n i).density (R n (i+1)).beta W.1 V.1 • inner ℂ (mateK (Scree.mid (M n (i+1)) B))
          (denZ (R n (i+1)) (P n) (A n (i+1)) W))
    (hCost:∀ᶠ n in atTop,∀i<k,|((R n (i+1)).v-(R n i).v).re|≤cost i)
    (S:∀n,GramM (Scree.mid (M n k) B))(A':∀n,Loom (Scree.mid (M n k) B))
    (f g:∀n,Orbit (Scree.mid (M n k) B)→Phys (Scree.mid (M n k) B)→L[ℂ]ℂ)
    (ε C₀:ℝ)(hε:0≤ε)(hC:0≤C₀)(he:ε≤1/2)
    (hE:∀ᶠ n in atTop,‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) k-
      partitionZ (actualPaperNativeOriginalScalarReset432 (S n) (-(S n).v)) (P n) (A' n)‖≤
      ε*‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) k‖)
    (hP:∀ᶠ n in atTop,‖actualPaperNativeOriginalCompensatedMarked432 (R n k) (P n) (A n k) (f n)-
      actualPaperNativeOriginalCompensatedMarked432 (S n) (P n) (A' n) (g n)‖≤
      ε*‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) k‖)
    (hQ:∀ᶠ n in atTop,‖actualPaperNativeOriginalCompensatedMarked432 (S n) (P n) (A' n) (g n)‖≤
      C₀*‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) k‖):
    ∀ᶠ n in atTop,
      ‖actualPaperNativeOriginalLinearMarked432 (R n k) (P n) (A n k) (f n)/partitionZ (R n k) (P n) (A n k)-
        actualPaperNativeOriginalLinearMarked432 (S n) (P n) (A' n) (g n)/partitionZ (S n) (P n) (A' n)‖≤
      (1+2*C₀)*ε:=by
  have hfloor:=actualPaperNativeOriginalAEReferenceFloorSequence432 P R A G T q d Q k cost Δ hΔ hlim hK ht hOut hBeam hCost
  let d0:ℝ:=(Δ/2)*Real.exp (-(∑i∈Finset.range k,cost i))
  have hd0:0<d0:=by unfold d0; positivity
  filter_upwards [hfloor,hE,hP,hQ] with n hf hnE hnP hnQ
  have hD:partitionZ (actualPaperNativeOriginalScalarReset432 (R n k) (-(R n k).v)) (P n) (A n k)≠0:=by
    exact norm_pos_iff.mp (lt_of_lt_of_le hd0 hf)
  exact actualPaperNativeOriginalCompensatedRelativeError432 (R n k) (S n) (P n) (A n k) (A' n) (f n) (g n)
    ε C₀ hε hC he hD hnE hnP hnQ

end
end Paper
#print axioms Paper.actualPaperNativeOriginalAEFixedDepthRelativeError432

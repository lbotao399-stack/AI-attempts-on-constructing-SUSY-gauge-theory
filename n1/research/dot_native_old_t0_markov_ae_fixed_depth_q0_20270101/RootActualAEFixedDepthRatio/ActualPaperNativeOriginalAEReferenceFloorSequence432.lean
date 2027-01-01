import ActualPaperNativeOriginalReferenceFloorSequence432
import ActualPaperNativeOriginalAEBalance432

/-! Fixed-depth original compensated denominator floor from the literal original AE stage chain. The positive reference limit and summed scalar cost remain explicit; adjacent balance is derived from the actual K/ht/hOut/hBeam and not assumed. -/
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
theorem actualPaperNativeOriginalAEReferenceFloorSequence432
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
    (hCost:∀ᶠ n in atTop,∀i<k,|((R n (i+1)).v-(R n i).v).re|≤cost i):
    ∀ᶠ n in atTop, (Δ/2)*Real.exp (-(∑i∈Finset.range k,cost i))≤
      ‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) k‖:=by
  apply actualPaperNativeOriginalReferenceFloorSequence432 P R A k cost Δ hΔ hlim _ hCost
  filter_upwards [hK,ht,hOut,hBeam] with n hKn htn hOutn hBeamn
  intro i hi
  exact actualPaperNativeOriginalAEBalance432 (hKn i hi) (htn i hi) (hOutn i hi) (hBeamn i hi)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalAEReferenceFloorSequence432

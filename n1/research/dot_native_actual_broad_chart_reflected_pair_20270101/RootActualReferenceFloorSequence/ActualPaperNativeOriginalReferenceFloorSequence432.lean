import ActualPaperNativeOriginalScalarLedgerFloor432

/-! Fixed-depth sequence consequence of the actual original scalar
ledger. The physical reference compensated partition tends to one
positive constant; only the exact adjacent original balances and
a fixed-depth summed scalar cost are needed for the observing floor. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory Filter
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {M:ℕ→ℕ→Side}
variable (P:ℕ→Grasp Y B e)
variable (R:∀ n i,GramM (Scree.mid (M n i) B))(A:∀ n i,Loom (Scree.mid (M n i) B))

theorem actualPaperNativeOriginalReferenceFloorSequence432(k:ℕ)(cost:ℕ→ℝ)(Δ:ℝ)(hΔ:0<Δ)
    (hlim:Tendsto (fun n=>actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) 0)
      atTop (𝓝 (Δ:ℂ)))
    (hbal:∀ᶠ n in atTop,∀i<k,partitionZ (R n i) (P n) (A n i)=
      partitionZ (R n (i+1)) (P n) (A n (i+1)))
    (hCost:∀ᶠ n in atTop,∀i<k,|((R n (i+1)).v-(R n i).v).re|≤cost i):
    ∀ᶠ n in atTop, (Δ/2)*Real.exp (-(∑i∈Finset.range k,cost i))≤
      ‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) k‖:=by
  have hn: Tendsto (fun n=>‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) 0‖)
      atTop (𝓝 Δ):=by
    simpa [Complex.norm_real,abs_of_pos hΔ] using hlim.norm
  have hpos:∀ᶠ n in atTop,Δ/2<‖actualPaperNativeOriginalCompensatedPartition432 (P:=P n) (R n) (A n) 0‖:=
    (lt_mem_nhds (half_lt_self hΔ) : Set.Ioi (Δ/2) ∈ 𝓝 Δ).filter_mono hn
  filter_upwards [hpos,hbal,hCost] with n hp hb hc
  exact actualPaperNativeOriginalCompensatedFloor432 (P:=P n) (R n) (A n) k cost (Δ/2) hb hc hp.le (by positivity)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalReferenceFloorSequence432

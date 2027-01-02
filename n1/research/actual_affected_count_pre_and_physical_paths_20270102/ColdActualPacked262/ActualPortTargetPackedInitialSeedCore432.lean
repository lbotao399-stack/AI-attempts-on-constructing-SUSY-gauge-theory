import ActualPortNativePackedSeedProducts432
import ActualPortTargetHeatOrderedCut432
/-! Exact physical doubled relative seed on the ordered native slot
instance. The packed negative spin pair matrix and reference are fixed;
there is no separate unitary choice or phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 1000000
def actualPortTargetPackedInitialSeedCore432(N:Side)[LinearOrder (Tx N (Fin 3))] :=
  let A:=-(spin N (Fin 3) spinJ)
  let s:Finset (Tx N (Fin 3)):=(actualPortTargetLowerCut432 N)ᶜ
  actualPortNativePackedSeedProducts432 s A
    (by
      obtain ⟨hu,hv⟩:=actualPortTargetPhysicalSpinJUnit432 N
      constructor
      · unfold A
        rw [star_neg,neg_mul_neg]
        ext i j
        have h:=congrFun (congrFun hv i) j
        by_cases hij:i=j
        · simpa only [Matrix.one_apply,if_pos hij] using h
        · simpa only [Matrix.one_apply,if_neg hij] using h
      · unfold A
        rw [star_neg,neg_mul_neg]
        ext i j
        have h:=congrFun (congrFun hu i) j
        by_cases hij:i=j
        · simpa only [Matrix.one_apply,if_pos hij] using h
        · simpa only [Matrix.one_apply,if_neg hij] using h)
    (by unfold A;rw [transpose_neg,(actualPortTargetSpinJRealityOnly432 N).2.1,neg_neg])
    (by
      unfold A s
      try rw [actualPortTargetCutDecEq432 N]
      first | exact (actualPortTargetPhysicalCutCommuteOrdered432 N).neg_right | exact (actualPortTargetPhysicalCutCommute432 N).neg_right)

end
end Paper
#print axioms Paper.actualPortTargetPackedInitialSeedCore432

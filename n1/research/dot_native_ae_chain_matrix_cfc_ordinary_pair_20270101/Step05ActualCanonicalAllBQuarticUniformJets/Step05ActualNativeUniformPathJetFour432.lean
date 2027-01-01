import Step05ActualNativeDescriptorUniformJet432
import Step05ActualNativeProductDerivativeFour432

/-! Actual ordered stored path matrix jets through degree4, with a
single factor constant independent of physical period. Repetitions of
any actual positive or negative predecessor link retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
theorem rawTopNativePathJetFromFactorFour432 {n:ℕ}[NeZero n]
    (D:ℝ)(hD:0≤D)(hB:∀d:RawTopNativePhysicalDescriptor432 n,∀k:ℕ,k≤4→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalDescriptorFactor432 d) 0‖≤D^k)
    (ds:List (RawTopNativePhysicalDescriptor432 n))(k:ℕ)(hk:k≤4):
      ‖iteratedFDeriv ℝ k (fun A:RawTopPhysicalPotential432 n=>fundamental
        (rawTopNativeDescriptorProduct432 ds A)) 0‖≤((ds.length:ℝ)*D)^k:=by
  let fs:List (RawTopPhysicalPotential432 n→Mat2):=ds.map rawTopNativePhysicalDescriptorFactor432
  have he:(fun A:RawTopPhysicalPotential432 n=>fundamental (rawTopNativeDescriptorProduct432 ds A))=
      rawTopNativeOrderedFunctionProduct432 fs:=funext (rawTopNativeDescriptorProductMatrix432 ds)
  rw [he]
  have hf:∀f∈fs,ContDiff ℝ 4 f:=by
    intro f hf
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf
    exact (rawTopNativePhysicalDescriptorSmooth432 d).of_le (by simp)
  have hC:∀f∈fs,∀j:ℕ,j≤4→‖iteratedFDeriv ℝ j f 0‖≤D^j:=by
    intro f hf j hj
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf
    exact hB d j hj
  have hh:=rawTopNativeOrderedProductDerivativePriceFour432 fs (0:RawTopPhysicalPotential432 n) D hD hf hC k hk
  simpa only [fs,List.length_map] using hh

theorem rawTopNativeUniformPathJetFour432:
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀ds:List (RawTopNativePhysicalDescriptor432 n),∀k:ℕ,k≤4→
      ‖iteratedFDeriv ℝ k (fun A:RawTopPhysicalPotential432 n=>fundamental
        (rawTopNativeDescriptorProduct432 ds A)) 0‖≤((ds.length:ℝ)*D)^k:=by
  obtain ⟨D,hD,hB⟩:=rawTopNativePhysicalDescriptorUniformJet432
  refine ⟨D,hD,?_⟩
  intro n hn ds k hk
  exact rawTopNativePathJetFromFactorFour432 D (by linarith) (hB n) ds k hk

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeUniformPathJetFour432

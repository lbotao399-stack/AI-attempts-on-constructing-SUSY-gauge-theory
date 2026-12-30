import PlySpin

/-!
# The polynomial action on the Grassmann algebra of free spinor letters
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel Recon.Free

def turnPair (g : GroupPair) (x : Spin × Spin) := (rS g x.1,rS g x.2)

theorem pair_family (x : Spin × Spin) : (fun g => turnPair g x) ∈ families (Spin × Spin) := by
  have a := linear_family (spin_family x.1) (LinearMap.inl ℂ Spin Spin)
  have b := linear_family (spin_family x.2) (LinearMap.inr ℂ Spin Spin)
  convert add_mem a b using 1
  funext g
  simp [turnPair]

theorem letter_family (x : Lett) :
    (fun g : GroupPair => fun i => turnPair g (x i)) ∈ families Lett := by
  let L := fun i : Fin 3 => LinearMap.single ℂ (fun _ : Fin 3 => Spin × Spin) i
  have a : (∑ i, fun g => L i (turnPair g (x i))) ∈ families Lett :=
    (families Lett).sum_mem fun i _ => linear_family (pair_family (x i)) (L i)
  convert a using 1
  funext g i
  simp [Finset.sum_apply,L,Pi.single_apply]

theorem algebra_family (x : Alg) : (fun g => rotA g x) ∈ families Alg := by
  induction x using FreeModel.ind with
  | c r =>
    simp only [AlgHom.commutes]
    exact const_family _
  | e l =>
    simp only [rotA_ev]
    exact linear_family (letter_family l) ev
  | o l =>
    simp only [rotA_od]
    exact linear_family (letter_family l) od
  | m _ _ a b =>
    simp only [map_mul]
    exact times_family a b
  | a _ _ a b =>
    simp only [map_add]
    exact add_mem a b

theorem model_pol (N : ℕ) (x : freeM.X N) (l : Module.Dual ℂ (freeM.X N)) :
    Pol fun g => l (freeM.rot N g x) :=
  scalar_family (linear_family (algebra_family (inc N x)) (l.comp (pr N)))

#print axioms FrameRotation.turnPair
#print axioms FrameRotation.pair_family
#print axioms FrameRotation.letter_family
#print axioms FrameRotation.algebra_family
#print axioms FrameRotation.model_pol
end FrameRotation

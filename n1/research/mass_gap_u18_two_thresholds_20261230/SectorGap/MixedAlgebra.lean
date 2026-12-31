import SectorGap.ProductDomain

/-!
# The closed supercharge algebra in the selected physical frame

The ordered products exist simultaneously precisely on the domain
of the Hamiltonian. The momentum operators are the Hilbert adjoints
of the physical lower-index generators, with equality of domains.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology
namespace SectorGap.Charges
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def spinEntry (p : Fin 4 → H) (i j : Fin 2) : H :=
  if i = j then
    if i = 0 then p 0 + p 3 else p 0 - p 3
  else
    if i = 0 then p 1 - Complex.I • p 2 else p 1 + Complex.I • p 2

variable [CompleteSpace H] {S : JointSpectrum H}
  {L ι : Type} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
  {x : H} {y : FourValues H} {z : FourValues (FourValues H)}

theorem cut_entry (a : x ∈ (translationOp X 0)†.domain) (i j : Fin 2) (n : ℕ) :
    S.cut n (spinEntry (lower X a) i j) =
      (bispinor X.fields.susy.P i j (cutVector X n x) : H) := by
  have e (k : Fin 4) : S.cut n (lower X a k) =
      (X.fields.susy.P k (cutVector X n x) : H) :=
    (cut_momentum X k (component_domain X k a) n).symm
  unfold spinEntry bispinor
  split_ifs <;> simp only [map_add,map_sub,map_smul,e,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul]

def Mixed (z : FourValues (FourValues H)) (p : Fin 4 → H) : Prop :=
  ∀ i b j c, z j c i b + z i b j c =
    (phase b * conj (phase c) * 2) • spinEntry p i j +
    (phase c * conj (phase b) * 2) • spinEntry p j i

theorem mixed (g : Twice X x y z) : Mixed z (lower X (time_of_twice X g)) := by
  intro i b j c
  apply tendsto_nhds_unique (S.cut_tendsto _)
  refine (S.cut_tendsto _).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [map_add,map_add,map_smul,map_smul,cut_entry,cut_entry,← product_cut X g,
    ← product_cut X g]
  have eq := congrArg (fun R : Module.End ℂ S.resolution.smooth =>
    (R (cutVector X n x) : H)) (algebra X.fields.susy i j (phase b) (phase c))
  simp only [anti,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    Submodule.coe_add,Submodule.coe_smul] at eq
  exact eq.symm

end SectorGap.Charges

#print axioms SectorGap.Charges.cut_entry
#print axioms SectorGap.Charges.mixed

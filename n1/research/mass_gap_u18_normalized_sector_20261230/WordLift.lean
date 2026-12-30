import PhysicalSector.NameJets
import PhysicalSector.WordBlocks

/-! Lift a word of good spinor letters without changing its length,
weight or ordered multiplication. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

def readPair (q : Bool) (a : Fin 3) (z : Spin × Spin) : Alg :=
  if q then ev (Pi.single a z) else od (Pi.single a z)

theorem read_generator (l : Letter) (a : Fin 3) :
    jetSymbol (FreeAlgebra.ι ℂ (l,a)) = readPair (bosonic l) a (factorPair l) := by
  rw [jetSymbol, FreeAlgebra.lift_ι_apply]
  cases l <;> simp [gaugeSymbol, weylSymbol, factorPair, gaugePair, weylPair, readPair, bosonic]

theorem lift_pair {q : Bool} {n : ℕ} {z : Spin × Spin} (h : z ∈ polarImage q n) (a : Fin 3) :
    ∃ p ∈ wordBlock n 1, jetSymbol p = readPair q a z := by
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨l,rfl,rfl,rfl⟩ := e
    exact ⟨_,block_single l a,read_generator l a⟩
  | zero => exact ⟨0,zero_mem _,by simp [readPair]⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨p,hp,ep⟩ := hi
    obtain ⟨r,hr,er⟩ := hj
    refine ⟨p+r,add_mem hp hr, ?_⟩
    rw [map_add, ep, er]
    cases q <;> simp [readPair, Pi.single_add]
  | smul c _ _ hi =>
    obtain ⟨p,hp,ep⟩ := hi
    refine ⟨c • p,Submodule.smul_mem _ _ hp, ?_⟩
    rw [map_smul, ep]
    cases q <;> simp [readPair, Pi.single_smul]

theorem lift_letter (l : LatticeDag.RingSplit.FreeModel.Name) (h : l.Good) :
    ∃ p ∈ wordBlock l.wt 1, jetSymbol p = l.letter := by
  obtain ⟨p,hp,e⟩ := lift_pair (name_pair l h) l.2.1
  refine ⟨p,hp,e.trans ?_⟩
  unfold Name.letter
  generalize l.1 = k
  fin_cases k <;> rfl

theorem lift_word (L : List LatticeDag.RingSplit.FreeModel.Name)
    (h : ∀ l ∈ L, l.Good) :
    ∃ p ∈ wordBlock (wt L) L.length, jetSymbol p = LatticeDag.RingSplit.FreeModel.word L := by
  induction L with
  | nil =>
    refine ⟨1, ?_, by simp [LatticeDag.RingSplit.FreeModel.word]⟩
    simpa [LatticeGap.word] using word_mem_block []
  | cons l L ih =>
    obtain ⟨p,hp,ep⟩ := lift_letter l (h l (by simp))
    obtain ⟨r,hr,er⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨p*r, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_comm L.length 1]
      exact block_product hp hr
    rw [map_mul, ep, er]
    rfl

#print axioms PhysicalSector.readPair
#print axioms PhysicalSector.read_generator
#print axioms PhysicalSector.lift_pair
#print axioms PhysicalSector.lift_letter
#print axioms PhysicalSector.lift_word
end PhysicalSector

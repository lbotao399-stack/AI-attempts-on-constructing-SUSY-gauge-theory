import FrameSpaces
import OrderedReading

/-!
# The undivided signed compression without an assumed frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n : ℕ} [NeZero n] {U : Config n} {B : ℝ}
variable (d : Band U B) {m : ℕ}
variable (p : PairBasis (gridJ physicalJ) (occupied d.H) m)
variable (q : PairBasis (gridJ physicalJ) (outputSpace d) m)

def basisReading : Reading d (m*2) where
  D := compressedMatrix p q (relativeReading d)
  L := p.expand
  R := q.expand
  inj := expand_injective p
  same := expand_same p q
  source := expand_range p
  read := compressed_action p q _ (fun x _ => relative_mem d x)

def orderReading : Ordered (basisReading d p q) where
  pairs := m
  order := lineOrder m
  coordinate := by
    intro i v
    change ⟪q.expand (Pi.single i 1),q.expand v⟫_ℂ = _
    rw [expand_single,expand_coeff]
  plus := by
    intro i
    change q.expand (Pi.single i 1) ∈ physicalPlus n
    rw [expand_single]
    exact read_into _ _ (expand_column q i)
  left := by
    intro i
    change p.expand (Pi.single (lineOrder m (i,1)) 1) =
      gridJ physicalJ (p.expand (Pi.single (lineOrder m (i,0)) 1))
    rw [expand_single,expand_single,p.paired]
  right := by
    intro i
    change q.expand (Pi.single (lineOrder m (i,1)) 1) =
      gridJ physicalJ (q.expand (Pi.single (lineOrder m (i,0)) 1))
    rw [expand_single,expand_single,q.paired]

theorem reading_exists (r : Function.Injective (plusRead (physicalPlus n) (occupied d.F)))
    (e : ∀ u, onFields d.H (gridJ physicalJ u) = gridJ physicalJ (onFields d.H u)) :
    ∃ l, ∃ T : Reading d l, Nonempty (Ordered T) := by
  have a (u : Fields n) (hu : u ∈ occupied d.H) : gridJ physicalJ u ∈ occupied d.H := by
    obtain ⟨v,rfl⟩ := hu
    exact ⟨gridJ physicalJ v,e v⟩
  obtain ⟨l,hl,⟨x⟩⟩ := fields_basis _ a
  obtain ⟨k,hk,⟨y⟩⟩ := fields_basis _ (outputs_stable d)
  have hdim := outputs_size d r
  have e2 : l*2=k*2 := hl.symm.trans (hdim.symm.trans hk)
  have eq : l=k := by omega
  subst k
  exact ⟨l*2,basisReading d x y,⟨orderReading d x y⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.reading_exists

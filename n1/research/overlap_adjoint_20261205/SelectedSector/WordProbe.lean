import SelectedSector.ProjectedResponse
import SelectedSector.OrderedWard
import SelectedSector.Folded

/-! A label appears once, between the same two compact words. All
operations are on the specified physical core. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} {D : Catalogue W} {a : OriginalRealCompactTest}
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)} {R : Roster C T G}

structure WordProbe (F : ContinuumFields S.resolution (Bool × W)) where
  bra : List (ActualGroundAtom F)
  ket : List (ActualGroundAtom F)
  test : OriginalRealCompactTest
  sign : Bool

variable (r : WordProbe F)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {V : JointSpectrum Y} {E : ContinuumFields V.resolution (Bool × W)}
    (B : Tags E Q bar)

def WordProbe.word (w : W) : List (ActualGroundAtom F) :=
  folded r.bra (realAtom F r.sign w r.test :: r.ket)

def WordProbe.read (B : Tags E Q bar) : W →ₗ[ℂ] ℂ where
  toFun w := ⟪value E r.bra,(B.R r.test r.sign w (E.word (words E r.ket)):Y)⟫_ℂ
  map_add' v w := by rw [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right]
  map_smul' z w := by rw [map_smul,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]; rfl

theorem WordProbe.evaluate (h : E.conjugate = F.conjugate) (w : W) :
    ⟪(E.vacuum:Y),value E (r.word w)⟫_ℂ = r.read B w := by
  rw [WordProbe.word,folded_inner E h]
  change _ = ⟪_,(B.R r.test r.sign w (E.word (words E r.ket)):Y)⟫_ℂ
  rw [B.read]
  rfl

theorem WordProbe.vanish {w : W}
    (hz : ∀ (f : OriginalRealCompactTest) p, (E.smear (p,w) f.val).act = 0) :
    r.read B w = 0 := by
  change ⟪_,(B.R r.test r.sign w (E.word (words E r.ket)):Y)⟫_ℂ = _
  rw [B.read,hz,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]

theorem WordProbe.transfer (B₁ : ∀ l, Tags (G l) Q bar) (hd : ∀ l, (G l).conjugate = F.conjugate)
    {w : W} (hc : R.contains (r.word w)) :
    C.rn (value F (r.word w)) =ᵐ[C.ν] (fun l => r.read (B₁ l) w) := by
  filter_upwards [R.carries_vacuum.mixed hc] with l hl
  exact hl.trans (r.evaluate _ (hd l) w)

#print axioms XuGap.SelectedSector.WordProbe
#print axioms XuGap.SelectedSector.WordProbe.word
#print axioms XuGap.SelectedSector.WordProbe.read
#print axioms XuGap.SelectedSector.WordProbe.evaluate
#print axioms XuGap.SelectedSector.WordProbe.vanish
#print axioms XuGap.SelectedSector.WordProbe.transfer
end XuGap.SelectedSector

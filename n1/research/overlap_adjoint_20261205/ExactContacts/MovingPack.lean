import ExactContacts.BlockTranslation
import ExactContacts.EnvelopePrice

/-!
# Averaging translated packings without any invariance requirement on the density
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {s : Finset (Link n)} {T : Finset (Site n)}

def slidePack (T : Finset (Site n)) (y : Site n) :=
  T.map (Equiv.addRight y).toEmbedding

theorem apart_slide (w : Apart s T) (y : Site n) : Apart s (slidePack T y) := by
  intro u h v k d
  obtain ⟨x,a,rfl⟩ := Finset.mem_map.mp h
  obtain ⟨z,b,rfl⟩ := Finset.mem_map.mp k
  have g := Finset.disjoint_left.mp (w a b (fun e => d (congrArg _ e)))
  apply Finset.disjoint_left.mpr
  intro l t q
  obtain ⟨i,r,rfl⟩ := Finset.mem_image.mp t
  obtain ⟨j,p,e⟩ := Finset.mem_image.mp q
  have c : (shift z).links j = (shift x).links i := by
    rw [shift_links,shift_links,Prod.mk.injEq] at e ⊢
    have u : j.1+(z+y) = i.1+(x+y) := e.1
    rw [←add_assoc,←add_assoc] at u
    exact ⟨add_right_cancel u,e.2⟩
  exact g (Finset.mem_image_of_mem _ r) (Finset.mem_image.mpr ⟨j,p,c⟩)

theorem slide_sum (T : Finset (Site n)) (g : Site n → ℝ) :
    (∑ y, ∑ x ∈ slidePack T y, g x) = T.card * ∑ x, g x := by
  simp only [slidePack,Finset.sum_map,Equiv.toEmbedding_apply,Equiv.coe_addRight]
  have a (x : Site n) : (∑ y, g (x+y)) = ∑ y, g y := Equiv.sum_comp (Equiv.addLeft x) g
  rw [Finset.sum_comm]
  simp only [a,Finset.sum_const,nsmul_eq_mul]

end ExactContacts.Fluctuation

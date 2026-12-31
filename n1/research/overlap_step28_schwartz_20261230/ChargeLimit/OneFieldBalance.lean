import ChargeLimit.OneFieldImages
import ChargeLimit.OneFieldSpectrum

/-! The diagonal mixed law is tested on states with one smeared elementary field. The two sides are Gram entries of order four and derivatives of order two. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Realization Spectral

def Balance (B : TestFamily) (m : Word → ℂ) (z y : ℂ) :=
  ∀ (d : Paper.Field) (n : ℕ) (f : ↥(B.atRadius n)) (i j : Fin 2),
    gram (entry m) (actR z y i n d f) (actR z y j n d f) +
      gram (entry m) (actL z y j n d f) (actL z y i n d f) =
        2 * ∑ μ, sigma μ i j * vector m d f μ

theorem balance_of_charges (B : TestFamily) (W : SectorBase T) (a : Supersymmetry T) :
    Balance B (vacuumNumber (kinBase W)) a.z a.y := by
  intro d n f i j
  let V := kinBase W
  have hf := B.inside n f.property
  unfold vector
  rw [← pairing,← pairing,left_image W a _ hf,left_image W a _ hf,
    right_image W a _ hf,right_image W a _ hf]
  simp only [← momentum_pair W]
  exact a.algebra i j (T.field d f (vacuum V)) (T.field d f (vacuum V))

theorem Balance.energy (hl : LocalMoments m) (h : Balance B m z y) : Inequalities B m := by
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  rw [← he] at h ⊢
  intro d f hf s
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hf
  apply spin_nonnegative (fun i => evaluation (kinBase W) (actR z y i n d f))
    (fun i => evaluation (kinBase W) (actL z y i n d f)) (a:=vector _ d f) _ s
  intro i j
  rw [pairing,pairing]
  exact h d n ⟨f,hn⟩ i j

lemma model (hl : LocalMoments m) :
    ∃ (T : QuantumTheory) (W : SectorBase T), WordCore W ∧ vacuumNumber (kinBase W) = m := by
  let D : Data := ⟨fun _ _ => 0⟩
  let V := GNS.hilbert hl.fields.positive
  exact ⟨_,V.prior hl.invariant D hl.fields,V.canonical hl.invariant D hl.fields,
    funext fun b => V.moment hl.invariant D _ b⟩

theorem balance_of_tests (B : TestFamily) (hl : LocalMoments m)
    (h : Ward.Tests m z y w) : Balance B m z y := by
  obtain ⟨T,W,hc,he⟩ := model hl
  rw [← he] at h ⊢
  obtain ⟨a,rfl,rfl,rfl⟩ := (Physical.ward_iff hc).mp ((Ward.criterion W).mp h)
  exact balance_of_charges B W a

end ChargeLimit.OneField

import Recon.Stmt.Points
import Recon.Proof.TowerSmooth
import Recon.Proof.InsertionTools
import Recon.Proof.CommonShift
import Recon.Proof.ProductFunction

/-! # The node `Tower`

The smearings are those of `Ins.exists_smearing`. All clauses hold for products of test functions, and products are total. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

/-- A function of the first point times a function of the others, continuous in the second factor. -/
theorem exists_front (k : ℕ) (h : Test) : ∃ B : 𝓢(Fin k → E4, ℂ) →L[ℂ] 𝓢(Fin (k + 1) → E4, ℂ),
    ∀ P y, B P y = h (y 0) * P fun j => y j.succ :=
  Proof.exists_tensor_comp h ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun j => .proj j.succ) :
    (Fin (k + 1) → E4) →L[ℝ] E4 × (Fin k → E4)) fun _ hy => funext fun j =>
      Fin.cases (congrArg Prod.fst hy) (fun j => congrFun (congrArg Prod.snd hy) j) j

namespace TowerAux

variable {T : Theory} (hT : FieldLaws T) (vac : ∀ x, T.U.trans x T.Ω = T.Ω)
include hT

include vac in
/-- Translations move through a smearing. -/
theorem smearing_trans {k : ℕ} {V : Fin k → T.L} {Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H} (hΦ : IsSmearing T V Φ) (a : E4) (P : 𝓢(Fin k → E4, ℂ)) :
    Φ (tr (fun _ => a) P) = T.U.trans a (Φ P) := by
  have e : Φ.comp (tr fun _ => a) = (T.U.trans a).toContinuousLinearEquiv.toContinuousLinearMap.comp Φ := by
    refine ContinuousLinearMap.ext_on (SchwartzKernel.products_dense E4 k) ?_
    rintro Q ⟨f, -, hQ⟩
    change Φ (tr (fun _ => a) Q) = T.U.trans a (Φ Q)
    rw [hΦ f Q hQ, hΦ (fun j => SchwartzMap.compSubConstCLM ℂ a (f j)) (tr (fun _ => a) Q) fun x => by simp [hQ]]
    have o : (⟨T.U.trans a T.Ω, PoincareRep.trans_mem T.Ω.2 a⟩ : T.U.smooth) = T.Ω := Subtype.ext (vac a)
    rw [trans_prod hT a V f T.Ω, o]
  exact DFunLike.congr_fun e P

include vac in
/-- The values of a smearing are smooth vectors. -/
theorem smearing_smooth {k : ℕ} {V : Fin k → T.L} {Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H} (hΦ : IsSmearing T V Φ) (P : 𝓢(Fin k → E4, ℂ)) :
    Φ P ∈ T.U.smooth := by
  change ContDiff ℝ ∞ fun a => T.U.trans a (Φ P)
  simp only [← smearing_trans hT vac hΦ]
  exact translateSmooth T.H k Φ P

/-- One more field in front. -/
theorem smearing_front {k : ℕ} {V : Fin (k + 1) → T.L} {Φ : 𝓢(Fin (k + 1) → E4, ℂ) →L[ℂ] T.H} (hΦ : IsSmearing T V Φ)
    {Φ' : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H} (hΦ' : IsSmearing T (fun j => V j.succ) Φ') (h : Test) (P : 𝓢(Fin k → E4, ℂ))
    (m : Φ' P ∈ T.U.smooth) (Q : 𝓢(Fin (k + 1) → E4, ℂ)) (mQ : Φ Q ∈ T.U.smooth)
    (hQ : ∀ y, Q y = h (y 0) * P fun j => y j.succ) :
    Φ Q = T.field (V 0) h ⟨Φ' P, m⟩ := by
  obtain ⟨B, hB⟩ := exists_front k h
  have q : Q = B P := by ext y; rw [hQ, hB]
  have weak (w : T.U.smooth) : ⟪(w : T.H), Φ Q⟫_ℂ = ⟪(w : T.H), (T.field (V 0) h ⟨Φ' P, m⟩ : T.H)⟫_ℂ := by
    rw [hT.field_star (V 0) h (GoT.cj h) (fun _ => rfl), q]
    have e : (innerSL ℂ (w : T.H)).comp (Φ.comp B) = (innerSL ℂ (T.field (T.star (V 0)) (GoT.cj h) w : T.H)).comp Φ' := by
      refine ContinuousLinearMap.ext_on (SchwartzKernel.products_dense E4 k) ?_
      rintro R ⟨f, -, hR⟩
      change ⟪(w : T.H), Φ (B R)⟫_ℂ = ⟪(T.field (T.star (V 0)) (GoT.cj h) w : T.H), Φ' R⟫_ℂ
      rw [hΦ' f R hR, hΦ (Fin.cons h f) (B R) fun x => by rw [hB, hR, Fin.prod_univ_succ]; rfl, List.ofFn_succ, List.prod_cons]
      exact hT.field_star (V 0) h (GoT.cj h) (fun _ => rfl) _ w
    exact DFunLike.congr_fun e P
  exact congrArg Subtype.val (Move.ext_weak T.U (v := ⟨Φ Q, mQ⟩) weak)

end TowerAux

/-- **The node `Tower`.** -/
theorem tower : Tower := by
  intro T hT vac
  choose Φ hΦ using fun (k : ℕ) (V : Fin k → T.L) => Ins.exists_smearing hT V
  exact ⟨Φ, hΦ, fun k V => TowerAux.smearing_trans hT vac (hΦ k V), fun k V => TowerAux.smearing_smooth hT vac (hΦ k V),
    fun k V h P Q hQ => TowerAux.smearing_front hT (hΦ _ V) (hΦ _ _) h P _ Q
      (TowerAux.smearing_smooth hT vac (hΦ _ V) Q) hQ⟩

example : Tower := tower

end Recon

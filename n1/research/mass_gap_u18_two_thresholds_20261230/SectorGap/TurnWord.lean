import SectorGap.TurnStrip
import Recon.Compose.Tube

/-!
# A wedge identity for the vacuum

The analytic function for the final labels is retained. Its value
at an interior boost is an ordinary integral against the same tests.
No unbounded boost on the Hilbert space is used.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

theorem continued (sw : StripWord) (sf : StripFacts) (hT : Operators T)
    (hL : LabelSpaces T) (hR : LabelRotations T)
    (cr : ∀ s : ℝ, ∀ f : Fin n → Test, Carried s f (fun j => GoT.pb (bz s) (f j)))
    (V : Fin n → T.L) :
    ∃ W, Continues T V W ∧
      ∀ (f : Fin n → Test), Wedge f → ∀ t ∈ Fixed.op,
        (∫ x : Fin n → E4, (∏ j, f j (x j)) * W (cboost 2 t (re4 x))) =
          ⟪(T.Ω : T.H), (wd T (turn (T := T) (-t) V) f : T.H)⟫_ℂ := by
  classical
  have core := Core.of_fields hT.fields hT.relativity.spectrum
  have vac : (T.Ω : T.H) ∈ Inv T := hT.fields.vacuum_trans
  choose W ext hW using fun B : Fin n → T.L => sw T core n B
  refine ⟨W V T.Ω,ext V T.Ω vac,fun f hf t ht => ?_⟩
  choose q qc hq using fun B => hW B f hf
  let Q (B : Fin n → T.L) (z : ℂ) := ⟪(T.Ω : T.H),q B z⟫_ℂ
  have good (B) : Regular (Q B) :=
    ⟨continuousOn_const.inner (qc B),(hq B T.Ω vac).1⟩
  let K (s : ℝ) := form (T := T) (T.Ω : T.H) (fun j => GoT.pb (bz s) (f j))
  have edge_eq (B) (s : ℝ) : Q B s = K s B :=
    (hq B T.Ω vac).2.2 _ (edge_real s) _ (cr s f)
  let U := turn (T := T) (-t) V
  have value (s : ℝ) : K s (turn (T := T) s U) = ⟪(T.Ω : T.H),(wd T U f : T.H)⟫_ℂ := by
    unfold K turn
    rw [form_apply,← lor_wd hT.relativity _ (bz_conj s),
      ← (T.U.lor (bz s)).inner_map_map (T.Ω : T.H) (wd T U f : T.H),hT.relativity.vacuum_lor]
  have z := diagonal sf hL hR U Q good K edge_eq value (t := t) ⟨ht.1.le,ht.2.le⟩
  rw [show turn (T := T) t U = V from undo t V] at z
  exact ((hq V T.Ω vac).2.1 t ht).symm.trans z

end SectorGap.Turn

#print axioms SectorGap.Turn.continued

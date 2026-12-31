import PhysicalSector.FreeRank
import LatticeDag.Split.Root

/-!
# `ChargesAct` from `ShortDistanceFrame`

`ShortDistanceFrame` contains Theorem 3 (b) of [OA `overlap_schedule_symmetry_dec26.md`]: with suitable numbers the charges tend to the charges of the free theory. If all variations were 0, the free
ones were 0 too, but `FreeFacts` has a free field `χ` with `Q̄⁰_+ χ ≠ 0`. So the leaf `ChargesAct` is no hypothesis of `Final`. The notes prove (b) from `a > 0`
[OA `overlap_supercharge_action_dec25.md`, Theorem 4], hence `ChargesAct` stays a step of a proof of the frame.
-/

noncomputable section

open Filter Matrix Function GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit (Free Frame FreeFacts)
open LatticeDag.RingSplit.FreeModel (freeM)

namespace LatticeOpen

/-- In a theory with a frame some field has a variation. -/
theorem act_of_frame {M : Free} {T : Theory} (F : Frame M T) (h : F.Free3) (f : FreeFacts M) : ∃ V, T.δb 1 V ≠ 0 := by
  obtain ⟨χ, χ0, ls, hi⟩ := f.chi
  by_contra n
  push_neg at n
  exact f.live χ χ0 ls hi (((h.δb 1 7 id _ χ tendsto_id (F.lift 7 id χ)).congr fun i => by rw [n, smul_zero]).unique Frame.To.zero)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- The facts about the functions `G` hold for all functions of the words, not only for those of `LatticeDag.functions`: at pairwise different points there is one `G`. -/
theorem facts_of_words (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o)
    (p : ∀ G, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → SmallPoints P ⟨opsOf op, G⟩ n) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩) (sm : SmoothPoints (P := P) ⟨opsOf op, G⟩) : LatticeFacts P ⟨opsOf op, G⟩ := by
  obtain ⟨G₀, sw₀, sm₀, facts⟩ := functions choice g l
  have f₀ := facts (p G₀ sw₀ sm₀)
  have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have near := near_of_ordered l.renorm l.contact l.many l.mass
  have hC := l.renorm.conventions
  have many : ManyFields D := Ordered.manyFields_of_ordered (D := o.notes D) (fun i N V => (hC.linear i N V).map_zero) l.contact.zero l.many
  have hs : SeamTranslation D := seamTranslation_of_raw g l.seam l.renorm.shift.translation
  have hθ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection, l.renorm.reflection, Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have q := (p G sw sm).labels choice box
  have pt := pointFunctions (Ordered.separatedWords_of_ordered near sw) sm l.renorm.fields q.full_turn
  have tr := translations b l.mesh pt
  have co : ∀ s, Turns (G s) (opsOf op s) := fun s k A B hA hB x x' hx hx' V => by
    obtain ⟨R, hR⟩ := LatticeDag.Xi.exists_rotation A B hA hB
    have xe : x' = fun j => R (x j) := funext fun j => LatticeDag.Xi.euc_inj ((hx' j).trans (hR _).symm)
    have i' : Injective x' := xe ▸ R.injective.comp hx
    rw [points_unique sw sw₀ sm sm₀ s k _ i', points_unique sw sw₀ sm sm₀ s k V hx]
    exact (f₀.rot s).covariant k A B hA hB x x' hx hx' V
  have rot := rotations_of_labels b l.mesh hθ pt adj co q
  have refl := reflectionPositivity b hs l.mesh adj pt rot
  exact LatticeLeaves.facts ⟨pt, tr, rot, (p G sw sm).der, refl, l.seam, many, (p G sw sm).chess⟩ b l.renorm.shift.translation adj

/-- **The leaf `ChargesAct`** from `ShortDistanceFrame` and the proved leaves. -/
theorem chargesAct {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (f : FreeFacts freeM) (h : RingSplit.ShortDistanceFrame freeM P) :
    Decay.ChargesAct P := fun s e => by
  obtain ⟨F, a, -, -⟩ := h s e (lorentzRestored_of_leaves l c ch s e).1
  obtain ⟨V, hV⟩ := act_of_frame F a f
  exact ⟨1, V, Or.inr hV⟩

/-- **The leaf `FieldEquations`** from `ShortDistanceFrame`. The frame identifies the fields of dimension at most `k / 2` with the free ones, so there are as many null labels as the free count asks for.
The count, `PhysicalSector.free_rank_all`, and the step from the frame to the ranks are by GPT-6 (#2121, operator Li Botao).
A proof of `ShortDistanceFrame`, `LatticeRotations`, `Derivatives` or `WordRotationO` must not use this theorem: the note proves the frame from the field equations, and the other three come before the limit theories. -/
theorem equations_of_frame {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (h : RingSplit.ShortDistanceFrame freeM P)
    (en : P.VacuumEnergyZero) (lr : P.LorentzRestored) : FieldEquations P E := fun s k => by
  obtain ⟨F, -⟩ := h s (en s) (lr s (en s)).1
  exact (PhysicalSector.frame_equations (built l c ch s) F k).mpr (PhysicalSector.free_rank_all k)

end LatticeOpen

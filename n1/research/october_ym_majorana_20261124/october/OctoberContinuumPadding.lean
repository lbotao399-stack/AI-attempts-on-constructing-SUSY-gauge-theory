-- SPDX-License-Identifier: Apache-2.0
import OctoberTransferPadding
import YM.Spec.Closed

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp.TransferPadding
open YM YM.RG YM.Source YM.Extraction YM.Cells YM.Spec

variable {G : Gauge}

private def unpacked (C : Family G) (d N p : ℕ) : TransferData (C.labels.level d) C.path N p :=
  {C.factory d N p with entries := (atCutoff C d N p).entries}

private theorem unpacked_eq (C : Family G) : unpacked C = atCutoff C := by
  funext d N p
  unfold unpacked atCutoff
  split <;> rfl

private def direct (C : Family G) : Family G := {C with factory := unpacked C}

private theorem direct_makes (C : Family G) (h : C.Makes) : (direct C).Makes := by
  unfold direct
  rw [unpacked_eq]
  exact makes C h

private def columns {C : Family G} {S : Table C.book} {d : ℕ} (X : Columns C S d) :
    Columns (direct C) S d :=
  ⟨X.dim,X.H,X.basis,X.realBasis,X.initial,X.amount,X.row,X.full⟩

private def trials {C : Family G} {S : Table C.book} {d : ℕ} {X : Columns C S d} (Y : X.Trials) :
    (columns X).Trials :=
  ⟨Y.depth,Y.width,Y.window,Y.scale,Y.positive,Y.zoom,Y.mark,Y.lift,Y.later,Y.gap,Y.allowed,Y.small⟩

private theorem valid {C : Family G} {S : Table C.book} {d : ℕ} {X : Columns C S d} {Y : X.Trials}
    {f : Order} (h : Y.Valid f) : (trials Y).Valid f :=
  ⟨h.ratios,h.same_stage,h.scale_down,h.conjugate,h.unit,h.responds,h.bounded,h.span,
   h.tuned,h.seams,h.generic,h.cheap⟩

private theorem ranks {C : Family G} {S : Table C.book} {f : Order} (h : RankWidths C f S) :
    RankWidths (direct C) f S := by
  intro d
  obtain ⟨X,Y,paid⟩ := h d
  exact ⟨columns X,trials Y,valid paid⟩

private theorem points {C : Family G} {S : Table C.book} {f : Order} (h : f.PointLimits C S) :
    f.PointLimits (direct C) S := by
  obtain ⟨P,mesh,vol⟩ := h
  exact ⟨P,⟨mesh.continuous,mesh.onK⟩,vol⟩

private theorem original_seed {C : Family G} {S : Table C.book} {f : Order} (h : Seed C f S) :
    Seed (direct C) f S :=
  ⟨direct_makes C h.cutoff,⟨h.ordered.reads⟩,points h.generic,h.kernel,
    ⟨h.copies.all,h.copies.centered⟩,ranks h.corrected⟩

/-- The source's continuum certificate transfers on exactly the same
    extraction and table, preserving its algebra, selected state and
    relativistic continuations. Only dormant transfer entries were edited. -/
theorem final_unchanged {C : Family G} {f : Order} {S : Table C.book} (F : Final C f S) :
    ∃ H : Final (family C) f S, H.sector = F.sector ∧ H.α = F.α ∧
      H.B = F.B ∧ H.A = F.A ∧ H.action = F.action := by
  let P (fac : ∀ d N p, TransferData (C.labels.level d) C.path N p) :=
    ∃ H : Final {C with factory := fac} f S, H.sector = F.sector ∧ H.α = F.α ∧
      H.B = F.B ∧ H.A = F.A ∧ H.action = F.action
  change P (atCutoff C)
  rw [← unpacked_eq]
  let H : Final (direct C) f S := {
    calibration := F.calibration
    room := original_seed F.room
    sector := F.sector
    α := F.α
    phase := ⟨F.phase.transport,F.phase.phase⟩
    B := F.B
    A := F.A
    action := F.action
    realization := ⟨F.realization.allWorld,F.realization.chosen,F.realization.qt⟩ }
  exact ⟨H,rfl,rfl,rfl,rfl,rfl⟩

end OctoberRecovery.Sharp.TransferPadding

#print axioms OctoberRecovery.Sharp.TransferPadding.final_unchanged

import ChargeLimit.PeriodSamples
import ChargeLimit.SelectedFlux

/-! The data being read, and the comparisons to check. None
of the numerical tests require an input limiting Gram matrix,
limiting Ward table, spectrum, or adjoint relation. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open Gaps
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}

structure Setup (D : Type) [AddCommGroup D] [Module ℂ D] where
  S : ℝ → Three → D → D
  q : Flux.Action D
  χ : Fin 3
  legs : Legs D
  probes : ℕ → D
  current : Clock D

structure Frame (D : Type) [AddCommGroup D] [Module ℂ D] (α : ℕ → Type) where
  meter : Measurements
  entry : Entries D
  ward : Table α
  bands : Ports α

abbrev Series (D : Type) [AddCommGroup D] [Module ℂ D] (α : ℕ → Type) := ℕ → Frame D α

def entries (V : Series D α) (n : ℕ) := (V n).entry
def tables (V : Series D α) (n : ℕ) := (V n).ward
def ports (V : Series D α) (n : ℕ) := (V n).bands
def meters (V : Series D α) (n : ℕ) := (V n).meter

structure Bounds (P : Setup D) (V : Series D α) : Prop where
  gram : GramTest (entries V) P.probes
  panels : Panels (tables V)

structure Tests (P : Setup D) (V : Series D α) (N : ℕ) : Prop where
  calibration : Calibration (entries V) (meters V) P.current
  samples : SampleTest (entries V) P.current N (tables V) (ports V)
  symmetry : Symmetry (tables V) P.χ
  derivatives : CalculusTest (entries V) P.S P.q P.χ
  grade : P.legs.Grading P.q P.χ
  commute : Commute P.q P.χ
  join : JoinTest (entries V) P.S P.q P.χ P.legs (tables V)
  cut : CutTest (entries V) P.S P.q P.χ P.legs (tables V)

def MeasuredTests (P : Setup D) (V : Series D α) (E : ℕ → ℝ) :=
  ∃ g₄ H N C L, Measured (meters V) E g₄ H N C L ∧ Flat.CurrentSides N H ∧ Tests P V N

structure Record (P : Setup D) (V : Series D α) (G : Entries D) (f : Table α) : Prop where
  form : ReadsGram (entries V) G
  functions : ReadsTable (tables V) f
  positive : Gram G
  total : Bridge.Total G P.probes

variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Table α}
variable {i u v : ℕ → ℕ}

theorem Record.retain (h : Record P (V ∘ u) G f) (hr : Retains u v) :
    Record P (V ∘ v) G f :=
  ⟨h.form.retain (N := entries V) rfl hr, ReadsTable.retain (F := tables V)
    h.functions hr,h.positive,h.total⟩

theorem Record.further (h : Record P V G f) (hi : StrictMono i) : Record P (V ∘ i) G f :=
  retain (V := V) (u := id) h (fun _ hs => hi.tendsto_atTop.eventually hs)

theorem Bounds.extract [∀ n, Countable (α n)] (h : Bounds P V) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ G f, Record P (V ∘ i) G f := by
  obtain ⟨i,hi,f,hf⟩ := h.panels.extract
  obtain ⟨j,hj,G,hg,hp,ht⟩ := (h.gram.further hi).limit
  exact ⟨i ∘ j,hi.comp hj,G,f,hg,hf.further hj,hp,ht⟩

end ChargeLimit.Heat.Period

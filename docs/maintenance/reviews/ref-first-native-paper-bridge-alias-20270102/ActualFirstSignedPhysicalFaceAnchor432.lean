import ActualFirstTopBasedChord432
import Paper.Functional

/-! True signed physical raw face pivot and lower positive
base, separate from physical oriented-start ownership. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
variable (N:ℕ+)

/-- Exact core copied fineSite definition is the literal Paper
Functional odd root once that module is imported. -/
theorem actualFirstFineSiteCoreEqPaper432 (x:Paper.Lattice N):
    actualFirstFineSiteCore432 x=Paper.fineSite x:=rfl

theorem actualFirstSignedFineSiteAtUnit432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice(N*2))(i:Fin 4):
    actualFirstSignedFineSiteAt432 N h center (x+Paper.unitStep i)=
      actualFirstSignedFineSiteAt432 N h center x+
        (if h.2 i then Paper.unitStep (h.1 i) else -Paper.unitStep (h.1 i)):=by
  unfold actualFirstSignedFineSiteAt432
  rw [show x+Paper.unitStep i-Paper.fineSite center=
      (x-Paper.fineSite center)+Paper.unitStep i by abel,
    actualFirstSignedSiteUnit432]
  abel

def actualFirstSignedPhysicalFaceBase432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice(N*2))(i j:Fin 4):Paper.Lattice(N*2):=
  actualFirstSignedFineSiteAt432 N h center x-
    (if h.2 i then 0 else Paper.unitStep (h.1 i))-
    (if h.2 j then 0 else Paper.unitStep (h.1 j))

end
end Step17Source.Occupied.HardTwo

import YM.CF.Index.Mod4

/-! Native index theorem at its actual guarded fine sources, packaged
with the two coarse admissibility bounds. No old coordinate import. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Index.Section Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPortGuardIndexRank432 {m B:Side}{e:ℝ}(b:Ample B e)
    (V V₀:Bkg (Domain m B))(hV:Guard V e)(hV₀:Guard V₀ e)(d:Site (CSide m B)):
    PlaqBound matter (links V) (1/60) ∧ PlaqBound matter (links V₀) (1/60) ∧
      (sea matter (links V) d).rank≡(sea matter (links V₀) d).rank [MOD 4]:=by
  have hg:256*e≤1/60:=by linarith [b.1,b.2.1]
  exact ⟨((hV.children b.1).shrink hg).2,((hV₀.children b.1).shrink hg).2,index_mod_four b V V₀ hV hV₀ d⟩
end
end Paper
#print axioms Paper.actualPortGuardIndexRank432

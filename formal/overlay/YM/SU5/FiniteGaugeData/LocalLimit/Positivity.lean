import YM.CF.Vp929.Ledger.Year

/-! # Exact reflection positivity of the comparison theory: not proved yet

The theorems about the continuum limit compare the lattice theory with one whose fifth dimension is finite.
That theory is exactly reflection positive, but its flow is not written yet for this matter field: with a constant pairing a
gluino mass appears. The axiom below marks the gap. It is false as it stands. No theorem that uses it counts as proved:
`receipt.py` accepts only the three standard axioms of Lean. The Steps 01 to 13 and 24 do not use it. -/
namespace YM.CF.Py.Rate
axiom exactTop_missing : ExactTop
instance : ExactTop := exactTop_missing
end YM.CF.Py.Rate

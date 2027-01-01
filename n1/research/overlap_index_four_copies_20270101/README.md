# Four copies: the index of the adjoint overlap operator modulo four

**Status: statements only. The six open statements below are not proved yet, and no leaf is closed.**

The aim is `4 ∣ signIndex (kernel U (fun _ => false))` for every SU(2) field inside the support of the gauge weight, without an index theorem from the continuum. On a refined lattice the fundamental bundle has a unit pair of colour vectors that is almost parallel along every edge. The pair gives a unitary matrix between four fundamental copies and `Ad ⊕ 5·1`, so the adjoint index is four times the fundamental one. The argument on paper is in [NOTE.md](NOTE.md); the Lean text is [`IndexFour/Statements.lean`](IndexFour/Statements.lean).

It uses `signIndex`, `Small`, `Covered`, `kernel` and `physical_index` of [`overlap_index_transport_20270101`](../overlap_index_transport_20270101/). The sites are any finite type with four commuting permutations.

| Statement | Content | State |
| --- | --- | --- |
| `PairExists` | after enough subdivisions an almost parallel unit pair exists | open, ours |
| `Intertwiner` | the pair gives a unitary `M`; the two kernels differ by at most `8ε` | open, ours |
| `FrameComm` | commutators of the four frames from the plaquette defect | open, ours |
| `SumIndex`, `CopyIndex` | `signIndex` of a direct sum and of copies | open, ours |
| `TrivialColour` | `signIndex` vanishes for trivial links | open, ours |
| `Compare` | two frames on different finite carriers, joined by a unitary matrix, have the same `signIndex` | named hypothesis here; supplied by `WilsonCompare.transfer` of [`overlap_wilson_comparison_20270101`](../overlap_wilson_comparison_20270101/), to be imported with the proofs |
| `Tower` | the refined links with their edge data; the adjoint `signIndex` does not change | named hypothesis, from the subdivision side |
| `four_dvd_index` | divisibility by four for the actual box, from all of the above | proved from these premises |

The refinement of the links is not written here; it belongs to the packet announced on issue #1686. Nothing here speaks about a trajectory, the measure or a limit.

Checked with Lean 4.19.0: `IndexFour/Statements.lean` compiles; `four_dvd_index` and `frame_box` use the standard axioms only.

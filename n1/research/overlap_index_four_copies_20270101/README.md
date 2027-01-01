# Four copies: the index of the adjoint overlap operator modulo four

**Status: the six statements and `Compare` are proved. The divisibility is conditional on one hypothesis, `Tower` (the refined links), which belongs to the subdivision side. No leaf is closed.**

The aim is `∃ k : ℤ, signIndex H = 4 * (k : ℂ)` with `H = kernel U (fun _ => false)`, for every SU(2) field inside the support of the gauge weight, without an index theorem from the continuum. On a refined lattice the fundamental bundle has a unit pair of colour vectors that is almost parallel along every edge. The pair gives a unitary matrix between four fundamental copies and `Ad ⊕ 5·1`, so the adjoint index is four times the fundamental one. The argument on paper is in [NOTE.md](NOTE.md); the Lean text is [`IndexFour/Statements.lean`](IndexFour/Statements.lean).

It uses `signIndex`, `Small`, `Covered`, `kernel` and `physical_index` of [`overlap_index_transport_20270101`](../overlap_index_transport_20270101/). The sites are any finite type with four commuting permutations.

| Statement | Content | Proof |
| --- | --- | --- |
| `PairExists` | after enough subdivisions an almost parallel unit pair exists | `pairExists` in `Main.lean`, from five closed nodes of `Section.lean`: `Edge.lean`, `Weight.lean`, `Cube.lean`, `Count.lean`; composed in `PairProof.lean` |
| `Intertwiner` | the pair gives a unitary `M`; the two kernels differ by at most `8ε` | `Inter.lean` (with `InterCore`, `InterBasis`, `InterColour`) |
| `FrameComm` | commutators of the four frames from the plaquette defect | `FrameNorm.lean` |
| `SumIndex`, `CopyIndex` | `signIndex` of a direct sum and of copies | `Sums.lean` |
| `TrivialColour` | `signIndex` vanishes for trivial links | `Sums.lean` |
| `Compare` | two frames on different finite carriers, joined by a unitary matrix, have the same `signIndex` | `Compared.lean`, from `WilsonCompare.transfer` of [`overlap_wilson_comparison_20270101`](../overlap_wilson_comparison_20270101/) |
| `Tower` | the refined links with their edge data; the adjoint `signIndex` does not change | **open**, the named hypothesis, from the subdivision side |
| `four_dvd_index_of_refined` | `4 ∣ indexValue r U`, a divisibility of integers, for the actual box and every field in the support of the gauge weight, given `Tower` | `Main.lean` |

The refinement of the links is not written here; it belongs to the packets announced on issue #1686. Nothing here speaks about a trajectory, the measure or a limit.

Checked with Lean 4.19.0: every module of this directory was compiled once, against existing objects of the imported packets. The exact type of each statement is an `example` beside its proof. `IndexFour.proved` and `IndexFour.four_dvd_index_of_refined` use only `propext`, `Classical.choice` and `Quot.sound`. A build of the whole repository from nothing was not run. [`NOTE.md`](NOTE.md) is the argument in words.

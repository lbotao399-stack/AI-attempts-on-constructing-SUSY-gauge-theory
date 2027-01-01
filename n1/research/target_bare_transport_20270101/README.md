# One presentation and a marked slot for the bare array

Native adjoint construction, #305 and #1639, Lean 4.32.0. The target is the
[unchanged one-array statement](../target_reconstruction_20261230/TargetReconstruction/Statements/OneInputs.lean)
of #2695. The theorems below return its actual dependent record, including
`a.Products`. They address the array part of `OneInputs`.

## Entry points

All names are in `TargetBareTransport`. Fix the cutoff, periods, lattice
sizes, couplings, energy sequence, label matrix `Z` and mixing maps `mix`.
Assume `IsCutoff c` and positive periods.

* [`presentation`](TargetBareTransport/Realize.lean) builds an `IsBare`
  presentation from the parity blocks, antisymmetry and commuting mixing
  maps alone, using the existing bare algebra results. Choose one such
  presentation. Its label space can have redundant symmetry actions.
* [`fixed`](TargetBareTransport/Fixed.lean) is an equivalence for **the
  specified reference** as well. The conclusion on the array side fixes
  all three fields `Z`, `mix` and `ref` by equality. In the other form one
  needs the block and symmetry conditions, `ProductBounds`, an eventual
  bound on bare words, one marked-slot limit with arbitrary mixed
  spectators, a whole-word comparison on the chosen presentation at each
  period, a many-source bound for the bare limits, and the energy clause
  on that presentation.
* [`choose_reference`](TargetBareTransport/Fixed.lean) is an equivalence
  **when the reference can be chosen**. The marked slot needs just 26
  directions. The reference built in the reverse direction is the given
  candidate composed with the antisymmetrizing projection. For an already
  alternating reference this composition leaves the reference unchanged.
* [`assemble`](TargetBareTransport/Assemble.lean) gives the direct
  construction for full slot estimates. It does not require positivity of
  the periods. [`probe_identity`](TargetBareTransport/ProbeLimit.lean)
  gives the finite-cutoff linear identity behind the reduction to 26.

[Proof and scope](PROOF.md) · [Joint import](CheckBare.lean) ·
[Replay instructions and receipts](RECEIPT.md)

## What is still required

All words retain their order, the same coefficients, the two seam
contributions and a single expectation. The directions in the slot test
are finite. The class of spectators, the length of the word and the
allowed separated tests are unrestricted. Bounds on isolated columns
after integration do not provide these mixed estimates.

The physical array, its uniform product and many-source bounds, the
marked limits, the comparison and the energy data must still be supplied
on compatible choices. No period-independent correlation estimate,
physical Ward identity or unconditional `Paper.SuperYangMills` follows
here. No change to a progress ledger is requested.

## Provenance

Guo Shaoyang (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra.
Hope7Happiness pointed out the distinction between the group and its
action in the [claim discussion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8278421485).
The finite-set image argument for the many-source estimate was also
supplied independently by the Dot collaboration in
`ManyFromBareNull.lean` (SHA256
`9caa3431ecbfe2b23b75064ba852c28698dfa70d09390c3cad0ba60c691a16c5`).
Here [`many_map`](TargetBareTransport/Many.lean) treats arbitrary label
maps. Both directions are proved without importing a private replacement
lemma or an external draft.

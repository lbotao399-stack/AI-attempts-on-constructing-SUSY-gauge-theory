# A filtered spin-two class and its first primitives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · adjoint overlap · supplementary analysis for E16.2. The human operator is Shaoyang Guo. The proofs, calculations and editorial checks are AI-assisted work by OpenAI Codex GPT-6.3 Astra. The two internal reviews are separate runs in the same model family. This note makes no change to the acceptance criteria or grades.

## Claim

The first question is whether a nonzero class in a bounded complex survives when the bound is removed. Work on one common sequence in the centered quotient of separated local fields. Use $q=Q_-$ and the mirrored chiral conventions in [the proof](PROOF.md). The bound called the top is the filtration on a field, in units of engineering dimension.

* In the sector of undotted weight two, dotted spin zero and charge two modulo four, there is one class at top $7$. Let $A$ be a jointly closed highest component representing it.
* The separated-field argument gives $\xi_*[A]=0$ on the algebraic union. It uses fixed-width transport between the two endpoint clusters and a single detector. No associative product of coincident local fields is assumed.
* Given the nonzero pairing on **that same selection**, the first possible lowering map is nonzero. The minimum top of a single primitive is $25/2$ and the minimum top of a double primitive is $12$. Rescaling the generators changes the coordinate of this rank-one map.

The [analytic argument](PROOF.md) and the [finite comparison](FINITE.md) separate the two steps. The result keeps the hypotheses of the original construction, including the November inputs. Transferring nonvanishing from the auxiliary periodic torus requires the joint magnetic comparison, normalized Ward identities and common short-distance scalar specified in §1. No assertion about an arbitrary zero-energy state follows. This does not construct all simultaneous Ward contacts or establish a spectral gap.

## Reviews and versions

[Inputs](Inputs.md) identifies [the 26 source files](UPSTREAM.sha256) at `fd51be19139e4eccc88401304d7f292a406dc87c`. The later [common-selection application](../overlap_gap_application_dec27.md) discusses the physical sequence in §§1–2. This package keeps the original source pin.

The [analytic review](PairingReview.md) and [finite review](FiniteReview.md) identify their pre-edit inputs by SHA-256. The proof here incorporates the small-gap singleton scalar correction, the reflection and polarization clarifications, and an explicit magnetic comparison assumption. The appendix spells out the common filtration bounds, both adjacent arrows and the rank argument. The review hashes and line numbers refer to the reviewed versions. [The package manifest](FILES.sha256) identifies the resulting files.

## Checking the finite calculation

Run these commands from this directory with the standard library of Python 3.10 or later. The first two commands check the files and compare recorded results without either matrix calculation. A checkout with the 26 originals or access to the pinned Git objects is required.

```sh
shasum -a 256 -c FILES.sha256
python3 -I -B -W error check.py --records-only
```

For a fresh calculation on a compute host run `python3 -I -B -W error check.py`. It executes both scripts with assertions enabled and requires byte-for-byte agreement with both saved outputs.

| Direct run | Basis and reduction | Exact check | Record |
|---|---|---|---|
| [verify.py](verify.py) | Divided jets and the two raising images | Integer identities and reduction modulo 65537 | [Output](verify.txt) |
| [independent.py](independent.py) | Ordinary jets and the joint raising kernel | Integer identities and reduction modulo 1009 | [Output](independent.txt) |

Both scripts ran on single CPU workers with Python 3.10.12, isolation and warnings as errors. Both exited zero with empty diagnostic streams. All ten shared rows agree, including the individual subspaces. The extra target at $(18,12)$ is empty. The finite argument states where the modular lower bounds meet upper bounds in characteristic zero. These ranks alone leave the physical connecting scalar undetermined.

During development a wrong sign in the color bracket failed the singlet test. In the profile control one first moment has zero width derivative by symmetry, so a sign change is undetectable there. The final check requires that zero and rejects the other 27 sign flips. The next question for broader source systems is which other filtered classes survive, with simultaneous compatibility of their contact equations.

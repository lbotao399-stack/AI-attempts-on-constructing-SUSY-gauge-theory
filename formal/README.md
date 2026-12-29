# Lean proof: port of a chiral gauge theory proof to SU(2) with an adjoint fermion

N = 1 supersymmetric SU(2) Yang–Mills theory is SU(2) gauge theory with one
left-handed Weyl fermion in the adjoint representation. OpenAI's published Lean
proof treats SU(5) with one left-handed Weyl fermion in three copies of
10 ⊕ 5̄. The two have the same structure, so this directory changes the group and
the matter in that proof and repairs what breaks.

**State: incomplete.** The representation, the pairing, the group constants and
the lattice matter field compile. The full theorem does not yet.

## What is here

| Path | Content |
|---|---|
| `upstream.json` | the pinned upstream commit, Lean and Mathlib versions |
| `overlay/` | files that are mostly new |
| `edits/` | changes inside files that are mostly upstream |
| `port.py` | assembles the project, or records the changes of a project tree |

The upstream repository has no licence, so its text is not copied here. To read
the changes, assemble the project and compare:

```sh
git clone https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -I formal/port.py assemble upstream project
diff -r upstream project
cd project && lake exe cache get && lake build SU5RelativisticProof
```

## What changes

| | SU(5), three 10 ⊕ 5̄ | SU(2), adjoint |
|---|---|---|
| Matter components | 45 | 3 |
| Tr over matter of X² | 12 Tr X² | 4 Tr X² |
| Pairing in the Wilson term | depends on a unit vector field | constant, since the adjoint is real |
| Center | acts faithfully on matter | acts trivially |

The last line is the real difference. Three arguments use the faithful action of
the center and need a new proof here:

1. **No mass term.** For SU(5) the center forbids a fermion mass on every gauge
   field. Here the invariant mass exists, and only the chiral phase excludes it.
2. **Flat backgrounds.** For SU(5) a center shift moves a flat background away
   from fermion zero modes. Here it cannot.
3. **Center sectors.** For SU(5) the matter suppresses the sectors with a
   center twist. Here the center symmetry is exact and the sectors have equal
   weight.

Supersymmetry is a further part; nothing upstream corresponds to it.

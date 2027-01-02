# Independent local proof replay

The finite-grid result is independent of the historical Lean 4.19
research-package union. Run it with the following exact dependency
environment:

- Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`,
  x86-64 Linux Release.
- Lean executable SHA256:
  `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.
- Mathlib Git revision:
  `81a5d257c8e410db227a6665ed08f64fea08e997`.
- Exact library dependency lock: [lake-manifest.json](lake-manifest.json),
  SHA256 `357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826`.

From the repository root, set `LEAN_PATH` to the build library roots of
that dependency lock and run (no existing project objects are required):

```sh
d=n1/research/u1_same_raw_word_graph_20270102
sha256sum -c "$d/SOURCES.sha256"
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U11DiscreteTaylor-period.olean "$d/Discrete/Taylor.lean"
```

The recorded run used a fresh output path and exited zero. The eleven
printed declarations, including `grid_limit`,
`derivative_from_grid` and `ordered_period_derivative`, depend only on `propext`, `Classical.choice`
and `Quot.sound`. See [CHECK.log](CHECK.log). There are no `sorry`,
`admit`, custom axioms or compiled numerical oracles. The source
normalizes the inequality with real (a_n>0), complex word moments,
eventually local grid bounds, and both positive and negative
displacements; no global estimate across a coincident insertion is
needed.

The output object SHA256 is
`a9205b81bd56a25dad9ee9bfe4e475a1e566000c8e2d7909b14a70c5d3b91ad8`
and the literal CHECK.log SHA256 is
`490e28ef5192a226d2fe51f2252b61977ba2b8a1b5d89a449c7c2f2eb9f4d00b`.
The object is not committed. This records a local Lean elaboration and
kernel check at trust zero, not a second independent full library
checker, and not an actual lattice bound. The proposed 4.19 raw-flux
union was not replayed and is not included in this evidence packet.

Research index regeneration is pending integration on a full checkout;
this bounded work-branch submission does not modify the shared index,
assessment, or other collaborators' files.

A separate successful strict replay of the reflected Gram criterion:

```sh
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U11Gram.olean "$d/Discrete/Gram.lean"
```

The second replay exited zero and has six declarations, all with only
the three standard axioms. See [CHECK-GRAM.log](CHECK-GRAM.log).
The actual object SHA256 is
`772cde5aa32be9e9089004b8ab95eca562989eff2b1a0f8a6092a1a00a6756cb`;
the log SHA256 is
`99212454755a29fe2446d2a7951b6bd3852ae8c81e2ab31ba48fd97873a222dd`.
This is the exact mixed-Gram analytic implication, not proof that its
physical reflected-kernel hypothesis has already been supplied.

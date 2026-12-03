# Reproduction and scope

The local checkout starts at main `496b64b7c802cf87e13431a8b22630ea45a352a2`. Run the following in this research directory. The first two Python scripts use only the standard library. The third uses SymPy 1.14.0. CPython 3.12.14 was used.

```sh
python3 -I -B verify_pressure.py
python3 -I -B verify_compact.py
python3 -I -B verify_scalar.py
```

All three exited zero. Their reported controls were:

- The signed pressure lower margin was \(96/3737>1/40\) and the lower determinant base was \(474885249/128000000\). The checker counted 2,700 closed words across 27 spatial period triples and checked three noncommuting compact-shift examples, three masses on the AP \(4^3\times2\) symbol, and the twisted inverse \(-2592\).
- The two-cut checker tested 2,304 marked word pairs and reproduced the exact unequal-arc variation \(16683/16339\). It checked 490 unnormalized AP mass coefficients including zero mass, 8,192 rescaled Pfaffian minors with 496 nonzero marks on a singular fixture, 25 mixed rescaling-derivative identities 100 mixed-depth covariance/price identities, 2,048 even Pfaffian minors for a rational noncoisometric mixed-depth fixture, and the rational all-coupling Hessian margin $7771/66899200>1/10000$.
- The scalar checker tested 4,650 kernel-decay cases, 90 four-value identities, 140 hole probabilities, seven monic Chebyshev degrees and 198 complete time-strip counts. These are finite algebraic controls; the arbitrary-volume estimates are proved in the notes.

The [mass-source note](mass_contact.md) also contains a stand-alone 392-coefficient replay, using four positive masses and both two-site AP holonomies. The archived project script `../shaoyang-verified-evidence-20261126/C14/verify_temporal_kinetic_character_coeffs.py` also passed 495 exact character coefficients for the mixed temporal-plaquette extension. The checks never numerically approximate a large-volume signed Haar integral.

## Strict Lean checks

The Std files use the official Linux Lean 4.36.0 compiler (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, release archive SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`). The repository's separate historical Lean project pins 4.19; this isolated task uses 4.36, as did the D04/D07 companion checks. Place the 4.36 binary on PATH. Each command produced an object file outside the task directory and exited zero. No generated objects are committed.

```sh
lean -DwarningAsError=true -o /tmp/D10-DiskPrice.olean DiskPrice.lean
lean -DwarningAsError=true -o /tmp/D10-TwoCuts.olean TwoCuts.lean
lean -DwarningAsError=true -o /tmp/D10-PinInertia.olean PinInertia.lean
lean -DwarningAsError=true -o /tmp/D10-ScalarContact.olean ScalarContact.lean
```

| File | Exported declarations checked | Meaning of the proof | Axiom output |
|---|---:|---|---|
| [DiskPrice.lean](DiskPrice.lean) | 6 | Gram identity, disk bound, inverse and compressed-inverse bounds, and abstract endpoint sharpness | Each lists `propext, Classical.choice, Quot.sound`. |
| [TwoCuts.lean](TwoCuts.lean) | 6 | Finite complex trace and outer Cauchy–Schwarz, partition variation and bounded test | First five list the standard three above; test_modulus_le_variation lists `propext` only. |
| [PinInertia.lean](PinInertia.lean) | 4 | Variational dimension loss, separated counts, common crossing label, chiral pin budget | Each lists `propext, Quot.sound`. |
| [ScalarContact.lean](ScalarContact.lean) | 3 | Four-value residual identity for an arbitrary joint test and the sharp degree-two scalar obstruction/attainment | Each lists the standard three. |

[RankLimitedPin.lean](RankLimitedPin.lean) is the byte-identical native Astra Mathlib source, 6,179 bytes with SHA-256 `017f4e3b2b517a5644043cbb376d677aa0e90729c3d4e424f79b8fac1cd32ad7`. It uses actual submodules and rank–nullity, two-sided inertia counts, a connected-interval argument, and elementary momentum/coordinate price inequalities. The continuity of a nonsingular Hermitian path's inertia and the Wilson index input are analytic receipts. The native source owner reported strict Lean 4.36 compilation of the eleven printed declarations with standard axioms. The independent local replay built the dependencies from pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (4,238 Lake jobs), then compiled the exact source under warnings-as-errors and exited zero. The coordinating agent reran the following command with identical output. Ten declarations reported `[propext, Classical.choice, Quot.sound]`; `disjoint_inertia` reported `[propext, Quot.sound]`. A separate file-mode compile and `leanchecker -v RankLimitedPin` also exited zero.

```sh
lake env lean -DwarningAsError=true --stdin < /workspace/d10-301/n1/research/november_d10_volume_uniform_source_20261203/RankLimitedPin.lean
```

The protected Lean sources contain no `sorry`, `admit` or custom axiom declarations. The formal results do not implement the Wilson lattice index theorem, the original full physical trace, Hilbert–Schmidt analysis in infinite dimension, the cutoff-first extraction, or the complete donor constructions. Their physical instantiations and assumptions are stated in the corresponding proof notes.

## Separately published rank review

The additional [rank proof and overlap review](rank_independent_review/REVIEW.md) was supplied at `6d5c4eee4ae7dbdf82b421b30b6c8963a2e3f830`. Its author replayed seven Lean 4.36 modules, 22 mathematical declarations with only the three standard axioms above, and kernel-checked each module. The packet also contains separate Lean 4.19 receipts for two abstract modules. The source, lake manifest and receipts are preserved byte for byte; they distinguish finite-matrix arguments from the imported physical endpoint counts. [Strict 4.36 outputs](rank_independent_review/receipt/lean436.txt) · [Kernel replay](rank_independent_review/receipt/leanchecker436.txt) · [4.19 receipt](rank_independent_review/receipt/lean419-core.txt)

In an isolated copy of its formal directory with the pinned Mathlib environment, `python3 -I -B replay.py` rebuilds all seven modules and validates the axiom whitelist. The present integration independently compared the entire subtree against its published Git tree, including every receipt. These contributor runs are distinct from the local checks reported above.

## Strict-subpole extension

From the research directory run `python3 -I -B verify_subpole.py` with SymPy 1.14.0. The exact output is

```text
6 noncommuting Mobius cases, 96 signed contact coefficients, 18 oriented probe/norm tests, 24 undivided comass tests including singular saturation: PASS
```

The check uses direct ordered Grassmann expansion with the original left tags. It compares the signed contact exponential and the oriented probe factorization on rational noncommuting matrices. The singular examples include a vanishing vacuum and a nonzero saturated coefficient. These finite matrices test the algebra. The original Wilson gauge integral in (1) uses the pinned exceptional-event and transfer inputs.

From the pinned Mathlib tree used above run

```sh
lake env lean -DwarningAsError=true --stdin < /workspace/d10-301/n1/research/november_d10_volume_uniform_source_20261203/SubpolePhysicalProbe.lean
```

The coordinating agent and independent reviewer each obtained exit zero. `mobius_probe` and `contact_inverse` each list only `propext`. `good_bad_combination` and `late_error` list `propext, Classical.choice, Quot.sound`. These four declarations bring the local strict replay to 34. Their formal scope is the ordered ring identities and real inequalities used to assemble the estimate. [Derivation and inputs](strict_subpole.md) · [Exact checker](verify_subpole.py) · [Lean source](SubpolePhysicalProbe.lean)

## Repository checks

From the repository root run:

```sh
python3 -I -B docs/maintenance/research_index.py
python3 -I -B docs/maintenance/research_index.py --check
git diff --check
```

The scope of the scientific packet is the Issue #301 directory and its generated index entry. No score, coordination registry or other owner's research files are part of the change.

## Reference-period results

The scripts below run from this directory. The first checks the flat symbols against finite free-Fock readings. The second checks the signed good/bad decomposition, including exact negative-vacuum examples, the noncommuting resolvent identity and the SU(2) quaternion rounding used on the good gauge event.

```sh
python3 -I -B verify_reference_flat.py
python3 -I -B verify_reference_window.py
```

The local two-sided inverse proof contains an additional reproducible isolated Python block with 24 displaced AP traces, three homogeneous excesses and 16 residual identities. The operator subtraction and temporal comparison each specify their exact example data. [Parametrix check](reference_locality.md) · [Operator check](reference_contact.md) · [Thermal check](reference_temporal.md)

From the pinned Mathlib checkout with Lean 4.36.0, run the following with `packet` set to the absolute path of this research directory.

```sh
lake env lean -DwarningAsError=true --stdin < "$packet/ReferenceWindow.lean"
lake env lean -DwarningAsError=true --stdin < "$packet/ReferenceParametrix.lean"
```

The seven ReferenceWindow declarations and two ReferenceParametrix declarations compiled strictly. All axiom outputs were subsets of the three standard axioms, with only `propext` needed for the noncommuting inverse identity. ReferenceWindow also passed the contributor's kernel replay. These are formal proofs of the stated algebraic assembly and norm steps. Their scientific application uses the analytic gauge, source and Fourier estimates in this directory. [Independent verification](reference_review.md)

## Scalar cumulants, coincident sites and cycle estimates

Run the following from the research directory.

```sh
python3 -I -B verify_massless_pair.py
python3 -I -B verify_scalar_cycles.py
python3 -I -B verify_scalar_mixture.py
```

The AP Wilson fixture passed for 256 complete connected pairs on a two-site-per-side torus, including 16 equal-site readings. At higher orders, 255 connected subsets through degree eight, 16,072 tagged cyclic orders and 256 reconstructed moments passed, including repeated site tags. The rational signed-mixture fixture checked 120 good-law conditional log coefficients through degree four against independent determinant differences. All 120 changed upon adding the undivided exceptional contributions, including a singular vacuum with a nonzero mark. The last fixture tests finite signed algebra and uses no gauge integration.

With the same `packet` and pinned Mathlib environment as above, the additional formal checks are

```sh
lake env lean -DwarningAsError=true --stdin < "$packet/ScalarForest.lean"
lake env lean -DwarningAsError=true --stdin < "$packet/ScalarShell.lean"
```

The forest module proves finite weighted path sums, cycle splitting and the spacing-power cancellation, including singleton paths. The shell module proves the dyadic power sums and Taylor exponent balance used in the free-cycle estimates. The scientific proofs supply the Wilson propagator bounds, the normalized signed good and bad contributions and the control of the continuum limit. [Review and independent replay](reference_review.md)

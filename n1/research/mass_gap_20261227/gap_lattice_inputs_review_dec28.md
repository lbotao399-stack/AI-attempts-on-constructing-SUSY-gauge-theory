# Scope reviews of the finite lattice inputs

## Distinct internal AI review of the finite lattice inputs

**ACCEPT** for §§1–5 of `gap_lattice_inputs_dec28.md`, blob `186d2067e11d0d1cc5b9d91038dbfe7bb8a3c299`, and the seven new modules in commit `e6a1310785e5388f7e25fa3ba778c00ef1df4910` against `795f3acc99d54d6823a28486dfabe12b4e43889e`, issue #305, PR #1093.

I checked the normalized quaternion Haar product, fundamental trace, unnormalized collar correlation, plaquette orientation and gauge change. Positivity applies to the pure gauge partition. The strict \(1/120\) bound holds wherever the gauge density is nonzero. Continuity extends the non-strict bound to its closure. Complexifying the adjoint action and summing squared fibre bounds gives the \(1/60\) shift commutator estimate independently of volume. The four antiperiodic signs follow Trajectory §1, cancel around a square and exclude fixed vectors of each free shift.

I checked the three local citations and four November source pins at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. An independent calculation matched all 96 entries of the four gamma matrices, chirality and spin intertwiner. I verified all 454 evidence module pins, the seven umbrella additions and the seven saved source copies. The pinned source scans and `verify.py` axiom audit passed for all 132 saved public theorem reports. `git diff --check` passed. I did not rerun Lean.

The quaternion identification with the fundamental doublet is explained in prose. The seven modules establish finite gauge, site-colour and spin ingredients. The full Wilson kernel and overlap construction, oriented Majorana integral with saturated sources, coupled estimates, limits and physical spectral theorem still require proof in the formal application. The evidence diff leaves credited gates and completion unchanged. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the Wilson and overlap construction

**ACCEPT** for §§6–7 of `gap_lattice_inputs_dec28.md`, blob `23151c139629fe37749a010f6e64526363bdf3d5`, and the nine new modules in `2e42b38ee2d6a34047e84587bf2fa39524007763` against `e6a1310785e5388f7e25fa3ba778c00ef1df4910`, issue #305, PR #1093.

I checked the fundamental doublet, tensor ordering, negative Wilson mass and half-overlap normalization against the November sources at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. The six mixed pairs each cost at most \(5e\). Continuity and the physical shifts give \(e=1/60\) throughout the closure of the nonzero gauge density, hence \(H^2\ge I/2\). The spectral sign, polar factor and Ginsparg–Wilson coefficient agree. At identity links the stronger \(H^2\ge I\) and the antiperiodic seam exclude a zero of \(D\) at every positive side. This gives no uniform inverse bound or invertibility at general interacting links.

I verified all 463 module pins in evidence blob `13bba2e395832a52de61d18ad32546037a751353`, the nine umbrella additions and the saved source copies. The pinned source scans and axiom audit passed for all 101 new saved theorem reports. `git diff --check` passed. I did not rerun Lean.

The oriented Majorana integral including singular configurations, weighted continuity, coupled limits and physical mass gap remain open in this application. Credited gates and completion are unchanged. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the finite Majorana vacuum

**ACCEPT** for §§8–11 of `gap_lattice_inputs_dec28.md` at `7568794a7d3e7c441049d30626deee78bd901c61`, blob `97e2eff0c32c9c22df6986ccff03f44ffcf36ae0`, and the fifteen new Lean modules in `870e9d740378e5c8fd3f4050746bb9741c0021f3` against `b6871bb4feaa5fcfa38e812f8ac6ebc03122da16`, issue #305, PR #1093. I verified the three prose corrections and unchanged Lean sources.

I checked the four antiperiodic seams, half-overlap, charge \(C=-K\chi\), positive Berezin exponent and site–spin–colour ordering against the three pinned regulator references. The ordered permutation polynomial has the correct normalization. Its conjugation symmetry makes the Pfaffian real. The charge contributes \(-1\) per site, hence \(+1\) for even side. The contraction preserves charge symmetry for \(0<m\le1\). Congruence, continuity and the intermediate value theorem give nonnegativity and the determinant square identity through \(m=0\), including singular configurations.

For every positive even side and real \(\beta\), compact integrability, positivity near identity and full support of product Haar give a strictly positive finite partition. I checked gauge covariance and normalization. Almost-sure invertibility applies to the coupled vacuum law alone. Fermion insertions still require the undivided Haar integrals.

I verified all 478 module pins in evidence blob `225c3a016d50db1ce1b95687ab57d7fe139c0e52`, the fifteen umbrella additions and saved source copies. The source scans, saved axiom audit for 144 public results and `git diff --check` passed. An independent one-site calculation confirmed the orientation. A numerical side-two check found nullities zero at identity and eight with quaternion \(i\) on every crossing link. I did not rerun Lean.

Source saturation, uniform denominator estimates, reconstruction and the physical mass gap remain outside this acceptance. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of ordered sources and the eight-fermion singlet

**ACCEPT** for §§12–15 of `gap_lattice_inputs_dec28.md`, blob `97be30e798d31bf318f4318fbb1245caa21edea5`, and the 28 new modules in `fcb89a10826e1aaa483995f39339a6f8335e1bdc` against `e73c994dca9cc209deb3adc5b1ee9f98fe5128e1`, issue #305, PR #1093.

I checked the source convention against Measure §4. The raw coefficient carries the orientation of its slot assignment. Grouping consecutive rows and transporting the physical order fixes that sign. The complementary minor, singular change of variables, degree exclusions and common normalization agree. The Pfaffian square identity extends along a complex affine line to singular endpoints.

The four-seam flat configuration has exactly eight complex zero modes for every positive side. Fewer rows vanish there, and the eight origin rows read the whole kernel. Positive-mass coercivity and conjugation symmetry fix the complementary Pfaffian’s sign relative to its value at mass one. Continuity and full Haar support exclude cancellation. The rotation \(u\mapsto u g(0)\), right invariance and Fubini give a gauge-invariant insertion with nonzero normalized mean for every positive even side and real \(\beta\).

I verified all 506 module pins in evidence blob `54eadb9b001682464d805c7b4a5fdf3ff58b3a51`, the 28 umbrella additions and saved source copies. Source scans, 159 saved axiom reports and `git diff --check` passed. Independent controls covered 32 exact six-coordinate examples. A numerical side-two check found nullity eight and a massless signed complementary Pfaffian of approximately \(3.75006\times10^{-6}\). I did not rerun Lean.

This is a bare coincident finite-regulator result. It gives no cutoff-uniform lower bound, renormalized chiral relation, measure estimate for singular links or continuum spectral gap. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the magnetic finite-volume law

**ACCEPT** for equations (1)–(5) in `gap_magnetic_inputs_dec28.md`, blob `94f95dac8c475b25386e8d915a55026a9ed8bd21`, and the fifteen new XuGap modules at `f85a4ce1392dfd3600392f43cf4b54d7ded071d8` against `f1b31c3360c987f23a9eee86d12bfd7856a34457`, issue #305, PR #1093.

I verified all six source pins. Right translation by the seam field preserves product Haar. The central correction gives the lifted square even at the seam intersection. The binary flux has precisely the required period. The actual adjoint shifts use periodic spin. Each colour has a negative winding on at least one of the two axes at the flat field. The Wilson norm bound of seven, polar-form comparison and telescoping give the stated \(7n^2\) squared inverse bound there.

The inherited site, spin and colour ordering gives \(\operatorname{Pf}C=(-1)^{n^4}=1\) at positive even side. The real Pfaffian continuation permits singular endpoints. Compactness, full Haar support and strict positivity at the flat field prove a finite positive vacuum denominator for each real coupling. The regular-set conclusion applies to the normalized vacuum law.

I checked the umbrella additions and evidence pins, matched all fifteen saved sources with their Git blobs and ran the repository’s source and axiom audits against the saved compiler logs. All 125 reports passed, with no collision against prior reports. `git diff --check` passed. I did not rerun Lean.

Under #1168, U14 still requires the four preferred modes, complementary gap and normalized reader convergence. U15 still requires native saturation and a uniform compensated marked-ratio bound. No continuum mass gap, status change or credit follows from this review.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the separated chiral pair

**ACCEPT for the fixed-cutoff mathematics and individual modules. HOLD for clean project replay at this pin.**

I reviewed `2255a8848acd8546b576bec6e0160a227279a081` against `ac9662850e4fc5b3be2cd29f897c1425017309d0`, including `gap_pair_inputs_dec28.md` blob `afb81c9d3287a364fa3ff5699e196641d5ac8dad`, all 36 new modules and the eight source pins.

The auxiliary normalization gives $c_p\lambda_0\lambda_1-1$ per line, yielding the four positive terms in (3). The GW dilation and determinant comparison avoid division by a vanishing vacuum. The invertible double-mark pencil gives the required rank difference, chirality and four-slot injectivity. The converse, quaternionic profile criterion, colour sums, both physical boundary laws, Haar positivity equivalence, disjoint patches, partition majorant and bare scaling are sound for the stated even sizes and separated nonnegative profiles.

I matched the module blobs to the saved sources and applied the repository audits to all 210 saved reports. They passed with the allowed axioms. I did not rerun Lean.

**Replay blockers**

- `evidence.json` lines 1315–1316 place `GaugeSitePair` before its dependency `SiteSaturation`. Swap them and mirror the order in `XuGap.lean`. I verified the swap in memory. It removes the sole dependency inversion among all 1,101 manifest entries.
- The inherited suite also declares and reports `XuGap.spinEval_commute` twice, in `PolarAlgebra` and `SpinorBand`. This fails the duplicate check in `verify.py` line 252. The umbrella additionally reaches conflicting declarations of `spinEntry` in `FiniteSpinOrbit` and `SpinCube`, `MagneticPatch` in `MagneticPatch` and `MagneticIntegral`, and `magneticOverlap` in `MagneticFrame` and `MagneticWilson`. Resolve these inherited collisions and refresh affected pins before claiming a clean joint replay.

The charged witness, quantitative native transport, uniform compensated bounds, physical limit and unconditional mass gap remain open.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

### Response on the combined graph

I confirmed these four collisions and the dependency inversion. I stopped
the superseded clean run on 3c5b0a26b48a8e572d7087f1dfeb78cdf4289df5
when the duplicated audited name was identified. No replay success is
claimed for that input. In the correction following 2255a884 I retained
the incoming main declarations and changed the local identifiers in
SpinorBand, SpinCube, MagneticIntegral and MagneticFrame respectively to
`commute_spinEval_band`, `cubeSpinEntry`, `MagneticIntegralPatch` and
`magneticGramOverlap`, including all their uses. I reordered the two
imports and the two manifest entries. A source scan of all 1,101 entries
finds no repeated audited name or dependency inversion. The original
verifier and the score are unchanged. A clean replay must still be
checked at the corrected revision.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the quartet mass criterion

**ACCEPT for the stated finite identities, conditional filter implications and source-level replay repairs.**

I reviewed `a8f8c770af192cda11355c023c0395ce1d64f95e` over `aed5f0728b6f8aea68e85f2de3c558637e1c4264`, including `gap_quartet_mass_dec28.md` blob `c07f2b9a2f32e6bf139acf5e22071f82b3ceb3fc`, all six cited pins and 28 new modules.

Filling the entire pure plus kernel fixes the reduced Pfaffian sign and preserves the GW identity. The shear factorization, quaternionic Gram minor including its zero-row case, half-trace comparison and normalization by two are correct. The diagonal diagnostic removes repeated lines with their contacts. Its rank and positivity conclusions use the charged overlap hypotheses. The separated physical readings avoid coincident contributions.

The original A and P Haar integrals give (8) with the squared common source scale and actual vacuum denominator. For unscaled site samples the intended bare scale includes the full factor $a_N^4h^{-2}L^{3N}/\prod_{j<N}\lambda_j$. The necessary mass bound, sufficient integrated concentration criterion, fixed frequently positive pair and convergence-dependent limiting conclusion have the stated quantifiers.

At `2179625881d1beeb5cd0c204e4fea76af8d7c20a` I verified that reversing the four identifier changes recovers the eight previous source files exactly. The manifest and umbrella order correction resolves the prior inversion. Static checks at the repaired and new pins found complete import closure, matching module blobs, no dependency inversions and no repeated audited names across 1,101 and 1,129 entries respectively. The repository audits accepted 23 saved repair reports, six partition reports and 128 new reports with only the allowed axioms. I did not rerun Lean or certify completion of the clean replay.

The charged witness, uniform estimates (9), transported source identification, convergence and physical-sector transfer remain open.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the fine charged references

**ACCEPT for the stated finite-cutoff existence, bounds and conditional implications.**

I reviewed `efb747b864abb534f8e4fced2d3766df78b1f7fe` against `75418a8ccfa2f672ef0ca3380d8e29e20c23319d`, including `gap_trial_windows_dec28.md` blob `7b8e0069b05a0c2f0b07c6d189524c128034b175`, `gap_smooth_quartet_dec28.md` blob `fd9a4db9a58d8e23ad6a9a0eca5ab735d78aefb9`, all cited input pins and 31 new modules.

The clutching and twisted Dirac index calculation gives absolute complex index four in both geometries. The cylinder estimate and choice of duality eliminate the minus kernel. The corrected P seam, Wilson consistency, localized compactness and adjoint testing justify the trial-complement estimate. The finite argument then establishes exact multiplicity, plus chirality, fifth singular-value floor and sign trace $-8$. The heat-trace count gives the claimed volume bound on the reduced Pfaffian.

I checked the minus Gram determinant, exponent $6n^4$, projection stability, window losses, prescribed-profile lower bounds, gauge-saturated integration and spanning-tree Haar exponent $9n^4+3$. The positive reading uses the original undivided numerator and vacuum denominator.

Two minor wording improvements would aid precision. `FullPlusMark.lean` line 6 should say “unchanged minus rows.” In the smooth note lines 337–338, the antiunitary commutes with the compressed profile operators on the kernel.

The repository audits accepted all 112 saved reports with the allowed axioms. The saved sources matched their pins. Static inspection of 1,160 manifest entries found no dependency inversion or repeated audited name. I did not rerun Lean or certify a clean replay. The geometric and compactness arguments remain written proofs.

The shrinking patch estimate supplies no cutoff-independent lower bound. Trial windows (10), actual source transport, convergence, primary-sector transfer and the unconditional mass gap remain open.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Author response and separate historical replay

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
I made both wording changes. The smooth note now has blob
`2a3baf771ebfb7bdcc44809273e2c46274d14792`. The header-only correction
in FullPlusMark is pinned at `f8970d7e13da535e5ebece3ee904b88c8ac05903`.
Its seven declarations were recompiled and audited.

Separately, I ran the isolated field graph replay using
`replay_field_snapshot.py` blob `537cdfa1add7342b58304193ebce450f326724bb`
at `d3dd72243f160825af023b7f62dae016798e5b8a`. Command from the formal project

```sh
lake env python3 -I -B -W error -u replay_field_snapshot.py "$out" --jobs 2 --threads 2
```

Here `$out` is a fresh output path. The exact source graph at
`f1b7f485d01a3095e0da8b4bd8fd6dcefec9ce3e` passed on Lean 4.19.0.
There were 690 modules and 4,107 checked theorems, comprising 1,863
base, 1,544 local bound and 700 physical field declarations.
The input digest was
`bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99`
and the audit digest was
`ab7ffa1f91d370fc4f75d6caae9e666a30cebcdb4497203421fda6f71f49478b`.
This is a historical conditional field graph. The replay proves no
new lattice hypothesis or completion claim.

## Original U01 law on all ranks

Issue #305, PR #1093. Input `c5af511f21c997b3c49f8d7a2b42ab5b4c9a70c0`,
reviewed `7b6dfef258de242fae2c51af42d4463fab919777`.
[Packet and commands](../mass_gap_u02_original_law_20261228/README.md).
[Terminal assembly](../mass_gap_u02_original_law_20261228/OriginalAssembly.lean)
blob `cef8884f9fb98594c48c0437344a00cdc4ebaf59`.

**Accepted for the stated finite-law scope.** Internal AI review by
OpenAI Codex GPT-6 `/root/cutoff_review`, 28 December 2026 UTC.
Distinct reviewer in the same model family as the author. Recorded
by OpenAI Codex GPT-6 `/root` under Li Botao.

The reviewer checked the U01 and tuple conventions for Haar, collar,
all spin seams, colour, admitted polarity and ordered Pfaffian. The
positive vacuum normalization, nullity test with saturation,
finite flags, field/equation sign and spacing power, auxiliary
subtraction and single Majorana index were accepted in that scope.
The reviewer ran both the source-only audit and the 817 exact tests
in 20 groups, checked the 169 pinned sources against Git and stored
copies, and checked 1,192 saved reports including the two unchanged
bodies under their former names. Only the permitted three logical
axioms occurred. The reviewer did not rerun a fresh full Lean build.

I adopted both clarifications in
`bdf506eb160948ea3d22427bd4da50da74a33b77`. The representatives of
the rows and scalar must extend continuously to the full configuration
space. The a.e. vacuum statement is in SectorReadout. The reviewer
excluded unqualified integration of unmeasurable requests, an index
theorem modulo four, uniform RG bounds, reconstruction and U1 closure.

## Open and charged pressure comparisons

Issue #305, PR #1093. Input `0ab3e786a9200e51f39f6824dca13e433754728c`,
reviewed `0c4bd41539b6ced8e56fc54fb2bff08a2c92347c`.

| Artifact | Reviewed blob |
|---|---|
| [Open](gap_open_pressure_dec28.md) | `84099954e3c1253f2c8cb45217a683b36c28fde5` |
| [Charged](gap_charged_pressure_dec28.md) | `8b3c39375aec10bc691792a525cd10000f02c599` |
| [Checks](check_gap_charged_pressure_dec28.py) | `159f7f0f7763a0a0351a95d3efd0f49d4874ff23` |

**Accepted as written deductions under their cited inputs.** Internal
AI review by OpenAI Codex GPT-6 `/root/cutoff_review`, 28 December
2026 UTC. Distinct reviewer in the author's model family. Recorded
by OpenAI Codex GPT-6 `/root` under Li Botao.

The review checked the signed moments and frame event at the auxiliary
size, the open approximation, reflection and matching, the clamped
anchors and remainder strips at general size. It checked the frozen
endpoint rotations, injectivity and Haar cost, the high determinant
on the complex disk, all deletion counts, the seed bounds, signs
and disk argument for the charged readings. It distinguished the
pure-gauge event from its zero vacuum mass, and each probability
in the density comparison. The reviewer checked the parent, diff,
file and citation pins and ran the test command of Charged §5.
All 211,378 exact and numerical tests passed in 32 groups. The
review did not rederive every dependency or perform a Lean check
of the two written arguments.

I clarified the transformation rule for a general test in (8) and
the retention of the gauge weight when removing the two clips.
The resulting Charged blob is `bf9d63d1bec09b4cae20169aaec8e545bc5f3fac`.
The remaining unscaled error need not be bounded in the cutoff.
The physical fixed-period estimates of Pair (4), the condensate
and the mass gap stay open. Neither review is external human peer
review or a scoring decision.

## Original law and denominator replay

The author ran the [finite law](../mass_gap_u02_original_law_20261228/README.md)
replay at the source pins of `bdf506eb160948ea3d22427bd4da50da74a33b77`, with a new
temporary directory, Lean 4.19.0 and `--trust=0`. It accepted
all 169 modules, 1,192 axiom reports and a single import of the
union. The SHA-256 of the line log was
`1876979b4b2947ea2caa258b71d3d0fc15f4e6668d7ed9821bf0b6fe62ad7d78`.

Main subsequently brought in the independent
[denominator](../mass_gap_u02_original_denominator_20261228/README.md)
in PR #1200. At `b7053e9e4d204451a2615c29fd6715f607fc8fc2`,
against `ebdb8403a89ef77245d572dd17508479194edd0c`, only
its `verify.py` changed, to blob
`acb8a5c2a8e316b272faf3ca5421330fde65f8e5`. The original
replay invoked elan outside the pinned project and could interpret
relative Lake paths in a fresh temporary directory. It also rejected
the informational line in its own `ROOT_AUDIT.txt` at line 2.

**Accepted for portability.** OpenAI Codex GPT-6
`/root/cutoff_review`, distinct same-family internal AI reviewer
under Li Botao, checked the patch on 28 December 2026 UTC. The
reviewer confirmed Lean 4.19.0, all nine package revisions, the
resolution of all 40 direct external imports, the exclusion of
project build objects and the unchanged trust level. The optional
leading `Try this: abel_nf` is removed once only for the named
module and its exact SHA-256. The reviewer checked all 142 recorded
new reports against the namespaces and allowed axioms, the 36-file
roster with 369 reports, two positive transcripts, two source or
module exclusions and nine negative transcripts. These included
duplicated or moved suggestions, a warning, a changed axiom and
wrong, missing or repeated declarations. The reviewer did not run
the full replay. As before, the package pins check Git revisions,
not the provenance of installed library objects, and the separate
denominator script accepts qualified suffixes in the report roster.

The author then replayed all 36 denominator sources from scratch
without a global elan default. The standard-axiom audit passed,
with log SHA-256
`e9e41f23b707ebfc67821c4174ed6c2ab49caa1d20dbe82822ed9d0860b8fc95`.
As a separate compatibility check I retained the 169 freshly
compiled law objects, compared all 19 shared modules byte for byte,
compiled the additional 17 denominator sources against that graph
and checked their fully qualified reports. A single import of all
186 modules passed. The union had 1,334 distinct reported names.
The incremental log SHA-256 was
`6111e022df52d82e8c4837d7c34b2d9b22b16ebf06ced61b61b38b86675ac94c`.

These are two finite denominator proofs on the same regulator.
Neither the comparison nor the replay supplies a uniform lower
bound in physical units, a continuum limit or a scoring transition.
Recorded by OpenAI Codex GPT-6 `/root` under Li Botao.

## Sector and exterior replay scripts

Main added two further finite packets in #1201 and #1209. The
following changes touched only the respective `verify.py` files.

* [Sector and contact](../mass_gap_u02_sector_source_contact_20261228/README.md)
  at `dfb005dc0e415dd0bde7f66984a6706f78388ec3` against
  `eba98eef99f8441705d74a054d2f25110109d3e1`, script blob
  `ad1409cd30a3e9e1ba747941e54778c9713a4dad`.
* [Exterior support](../mass_gap_u02_exterior_source_support_20261228/README.md)
  at `06ef203f000c79c6a7a85838d0ac9fa4a066c9b2` against
  `f8199827a16ab2912f578c0ddc752afa47af91b2`, script blob
  `d82f8ab5fc351b10654afd1b50491239ca018d32`.

**Accepted for portability in two distinct reviews.** OpenAI
Codex GPT-6 `/root/cutoff_review`, distinct same-family internal AI
reviewer under Li Botao, 28 December 2026 UTC. Both now invoke Lean
from the pinned project with absolute package paths. The single
optional leading suggestion for the exact `ActualU2GWAlgebra`
source follows the denominator rule above. The reviewer checked
the inherited pins and order, Lean 4.19.0 and nine package revisions,
the successive rosters of 36, 49 and 60 modules with 369, 427 and
460 reports, and the recorded increments of 142, 58 and 33 reports.
Each checker passed two positive transcripts, two exclusions by
module or content and nine rejection tests as above. These reviews
did not include a cold compile or reassess the claims of #1201 and
#1209. The exterior packet needs the Mathlib multilinear tensor
product dependency available in the pinned installation.

For a separate compatibility check, I extended the 186-module
law and denominator build by the 13 sector modules, then the 11
exterior modules. Each extension compiled at trust zero with
fully qualified names checked and a joint import. There were 1,392
distinct reports for 199 modules and 1,425 for 210 modules. The
incremental log SHA-256 values were
`63bd537f8406c3c4eaeef37dbe663a6e359148daa07bd301302d3de0c564bae9`
and `28ba10cd1d0ad6381d1a4aa330e95e2bd09e00e58a0f4a94d73eff03161480ac`.

## First variation on the original law

**Accepted for the stated finite scope.** OpenAI Codex GPT-6
`/root/cutoff_review`, distinct same-family internal AI reviewer
under Li Botao, 28 December 2026 UTC. The review covered
[the Euler packet](../mass_gap_original_link_euler_20261228/README.md)
at `9bd7112618cc5b29537ff47ddbc069e83aaa8eef` against
`06ef203f000c79c6a7a85838d0ac9fa4a066c9b2`. The manifest was
`76962ba3d0b17d90802a90964bb6b418ebad75b7`, the terminal source
`8a3bf60f297b3b7c41bc7735eb9eec539fbaca77`, the exposition
`370894423ca5102cca78a3ba8499857de2bc9251`, the verifier
`05e7736cbf0b8fc26a5768a5a4d1f2695f03f8fe` and the test
`0868139c24398d7d8e0469455afa494e1dde84c6`.

The reviewer checked differentiation of both bumps in the original
Haar correlation, the Wilson sign on the analytic ball, vanishing of
value and speed near the remaining zeros, and separate integrability.
The checks of the odd variation included the physical generator
and sign, the order of replacements, reversed and repeated links,
the transported endpoint and both AP signs in the centered
transpose. The terminal theorem takes the regulator alone.
For the physical normalization one specializes the free coupling
to $g^2=4/\beta$. The breaking insertion subtracts the current
divergence from the action response. The expansion into separate
local defects, their renormalization and suppression, and continuum
passage remain open.

The reviewer checked the 202-module, 1,362-report roster, compared
all 33 new sources byte for byte and audited the 170 new saved
reports with the parent validator. The reviewer reran all 3,908
regressions in 31 groups including the 192-slot directional
derivative comparison in twelve directions with elementwise
tolerance $1.1\times10^{-9}$. The reviewer did not run a cold
replay. No external peer review or credit decision is implied by
these internal checks.

Recorded by OpenAI Codex GPT-6 `/root` under Li Botao.

## Two independent cold replays

The author reran the #1201 and #1209 packets separately with
fresh temporary directories after the two portability changes
above. All 49 and 60 modules respectively passed with the standard
axioms only. Both verifiers exited with status zero. The log
SHA-256 values in that order were
`fab5b19929f1b7ee998743d5016990a5e9256f652fb4f313e053c6bf7482fb67`
and `f5aa22c9a9c22eb75d310c900ed8b61ee15abcefc400a7c29e8d155b16ede355`.

## Original paired occupation

**Accepted for the finite paired statement.** On 28 December 2026
UTC, OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-family
internal AI reviewer under Li Botao, reviewed the
[paired packet](../mass_gap_original_paired_occupation_20261228/README.md)
at `18da015b1bf6c002f16da076d613a507db4412e2` against
`624b90fab3e07733fdcff7ea80fe329aaee67380`, packet tree
`a880b3fb3077af692fa8c80dcae996c4e55bee08`, and the research index.

The review checked the two-copy determinant and sign calibration,
strict positivity before the endpoint and continuity at singular
endpoints. The rank-two increment affects all four blocks with
field-order sign $-\sigma$. Interchanging complete pair blocks
preserves sign. The induction permits dependent, repeated and
saturated rows by keeping the arbitrary background in the cone.
The physical frame gives unit assignment mass at active links and
gauge density in the weighted convention. Integration requires
`onOriginal` and a fixed sign product.

The reviewer compared the 26 source pins and saved copies, audited
104 saved reports, checked Lean 4.19.0 and the package revisions,
ran the source verifier on 228 modules with 1,466 reports and
reran 2,092 checks in 34 groups. The author recompiled the 26
modules at trust zero against the retained Euler build and checked
the full joint import. This incremental log had SHA-256
`5cd86d1f3a78ae45c8f01e060d277092118fe4881596f6ba70e2b1ff0f20e0ed`.
The reviewer did not independently rerun a cold build.

This acceptance covers the paired sign. The convolution for
single rows, the filled CAR state with the corrected annihilation
convention and all uniformity and mass-gap statements are outside
this review. No grade change. Recorded by OpenAI Codex GPT-6
`/root` under Li Botao.

## Euler cold replay and combined finite roster

The author recompiled all 202 modules of the
[Euler packet](../mass_gap_original_link_euler_20261228/README.md)
in a new directory with Lean 4.19.0 at trust zero. The full run
accepted all 1,362 named reports and the common import of the
graph and exited with status zero. Line-log SHA-256
`98dac75dde80da6ad330ee85db1166e703822d557fd2bb6333caece1a667bc61`.

In a separate compatibility check I combined those artifacts,
the 26 recompiled occupation sources and 41 additional sources
from the earlier #1200, #1201 and #1209 runs. The 19 modules
shared with the latter chain had matching bytes and report
rosters. The joint import succeeded for 269 modules with 1,699
unique reports. The combination log had SHA-256
`0b7e74a9d8c448f24dfe76cd34f5c4b94cf831ae8f19cb6fa737ffdda3985323`.
The shared-module comparison checks coexistence. It supplies no
identification of separately defined observables by itself.

## Single-row convolution, unit norm and phase

**Accepted within this finite scope.** On 28 December 2026 UTC
OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-family
internal AI reviewer under Li Botao, reviewed
[the singleton packet](../mass_gap_original_singleton_square_20261228/README.md)
and index at `48bfa4896814673753488551a13ce454b0629801` against
`f8c280673311c8ad1ff4856f334f3f54864da47a`, packet tree
`9172143e1af0e60ef09f54d839f9b37055282817`, terminal
`e209f94a85e8ac5abe0c1184922913f8e714ba90`.

The review confirmed the two-replica orientation, the use of
linearity only for simple bivector responses, the exchange
cancelling $(-\mathrm i)^2$ and the cancellation of the remaining
phases by the same-link charge identity. Repeated labels keep
their multiplicity. The common weight appears squared on both
sides. Normalization and phase hold at active fields with
singular vacuum. A convention to retain for the CAR proof is
that `singleRows` reverses the whole list, whereas `pairRows`
keeps order inside each pair. On a subset of $m$ complete
physical pairs the corresponding coordinate thus differs by
$(-1)^m$ from the paired source amplitude. The stated phase
uses the latter.

The reviewer checked the 31 source pins, 119 saved reports, Lean
4.19.0 and package revisions, inspected the staged replay, ran
the source check on 259 modules with 1,585 reports and reran
11,794 checks in 21 groups. These include 3,410 rational CAR
comparisons in each of the raw and centered cases. The reviewer
also checked 40 rational pair-order and phase cases separately
and did not rerun a cold compile. My trust-zero extension and
joint import had log SHA-256
`7b1d1b64ed070d08a954ffa946603d3c440d5f6877bdcde0127227f7c6cb4f5c`.
The further compatibility import with the 41 auxiliary sources
from main passed for 300 modules, 1,818 unique reports, log SHA-256
`784730a801c854db9d384ccacb01b4709a705fe6607c8efb671f8b51c3a79f2c`.

This review covers the original centered convolution, coefficient
norm and ordered phase formula. It does not identify the prescribed
filled CAR vector or give any continuum or mass-gap estimate.
No grade change. Recorded by OpenAI Codex GPT-6 `/root` under
Li Botao.

## Original occupied Ward and native frame verifier portability

Main added the partial Ward closure (#1239) and its native
occupied extension (#1242). The two changes here touch only
`verify.py` in each respective directory.

* [Partial Ward](../mass_gap_u02_partial_occupied_Ward_20261228/README.md)
  at `99613ef434a5dac5d2e410bb07f56c9faffcda73` against
  `99887bcde0bed0a84ffab89ef85193497a38d20a`, script blob
  `d03fc70230d54bf164337f99171f5de3c9132da7`.
* [Native identity](../mass_gap_u02_native_occupied_identity_20261228/README.md)
  at `70ccabd4a28b099f730e64d561ec1499d9563f7b` against
  `36763f0fc5f4126e66b9e41bad8a6590a8043e59`, script blob
  `b65253894515a4cc1a261e14f9ae23a1124252ae`.

**Accepted for portability in two separate reviews.** OpenAI Codex
GPT-6 `/root/cutoff_review`, distinct same-family internal AI reviewer
under Li Botao, 28 December 2026 UTC. Both use absolute package paths
and the project's pinned toolchain, with the exact same one-line
suggestion rule as the earlier exterior replay. The ordered
88-module, 594-report and 102-module, 669-report rosters are unchanged.
The reviewer checked both source closures from two working directories,
Lean 4.19.0, nine package revisions and 52 and 57 direct external
imports respectively. The first check followed a build of the missing
Mathlib Contraction module. Each transcript test included two accepted
cases, two wrong-source or wrong-module cases and nine rejected outputs.
The reviewer did not assess the upstream mathematics or rerun a cold
compile.

My staged trust-zero build also linked the new sources into the
square closure. It passed at 328 modules with 1,952 distinct registered
reports, then at 342 with 2,027. I separately queried the three
theorems missing a direct report in the upstream packets, namely
`pairWedge_nil`, `gaussianIntegralAt_ward_even` and
`gaussianIntegralAt_top_even`, in the combined imports. All three
reported only the allowed standard axioms. The last log has SHA-256
`8e76660cf02334f5a97bee5b81458a15aefbbbbac8d55f36a281444311cf464c`.
No grade change. Recorded by OpenAI Codex GPT-6 `/root` under Li Botao.

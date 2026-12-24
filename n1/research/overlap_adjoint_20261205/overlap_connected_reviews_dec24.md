# Technical reviews and exact controls for the connected source estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap.
Operator Li Botao. OpenAI Codex GPT-6 /root, derivations,
checker and transcription, 24 December 2026 UTC.
Original input **1ea2c7879acec4f7cea12ae2d41a3ffee6073277**.
Proof and test **ceb60268846c6661c312c2cdcdc80bc9e78dec48**.
The signed reviews below are separate internal AI technical
reviews in the same model family. No external human refereeing
or formal verification is asserted.

## 1. Conditional algebra

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit.**
At **1fd840b95ca341f696fc4d4677edac8d1b512cfb**,
[columns](overlap_connected_rows_dec24.md)
**3da6158a55db5e424a52e0a1acb360b42ffa8963**
and [conditional products](overlap_connected_products_dec24.md)
**4830868fa15523d9ab166c1990270e2944034531**.
Conditional on coarse rotations every unmatched fine root is
independent and centered. Matched corners cost $9^{-l}b_r b_s$.
The free lower bound is on one orbit. Positive masses include
$m=1$ with the original $|D|$ splitting. The same marks must be
used on the two skew slots. Positive compositions give $d^d$
from Cauchy followed by $e^d$ from the exterior bound. Checked
the conditional and outer Hölder exponents, common frozen profile
rank and the gain $\beta d^{-1/4}$ per two exceptional clover rows.
The reviewer ran git diff --check and the pinned joint and clover
suites. Two independent stdin runs with python3 -I -B -W error -
passed 49,036 assertions including six-tag marked products,
conditional laws, a same-copy negative test and the common rank.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review.**
At **765681e7b24e3532c7d09faf45a6b5897dd01581**,
[inverse](overlap_connected_inverse_dec24.md)
**7bdb31149bde4897c9b7af6c26e97ef0caa328fc**
and [tower](overlap_connected_tower_dec24.md)
**fc68b672fb5d4c0d14807a1597734dce0071be51**.
The coherent interval covers $a/u\le m\le a$ when
$u\log(2+u)=o(\ell)$. Checked the two series, ordinary
$L^{4/3}$ pair, remaining $L^4$ determinant, derivative
interpolation and reverse Doob. The convex mixtures of adjacent
conditional laws preserve the maximal bounds over the whole
segment. Both differentiated linear terms are centered.
Seven factors at $8p$ suffice. With half the available
exponent already sufficient in the inverse estimate, the
stated weakened rates hold. No variation square function for
moving atoms follows. The reviewer verified 19 links, five
prior commits and four base blobs and ran 74,289 earlier tests.
Independent stdin replay passed 444 exact checks on eight
tags, a weighted tower and the differentiated drift.

The reviewer's segment check is included in the new script.
For disjoint unit quadratic monomials $A,B$, take the four
equally weighted leaves $e^B,e^{4A},e^{-B},1$. Their mean
is $e^A$. Between $e^A$ and $e^B$ the endpoint reciprocal
norms at unit radii are two. At the midpoint
$(1+(A+B)/2)^{-1}=1-(A+B)/2+AB/2$ has norm $5/2$.

## 2. Fields and amputation

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit.**
At **c475ddf6344dda4f470e5baa5bb1722b999de036**,
[frames](overlap_connected_frames_dec24.md)
**fc43ecf43d11aea1c1a11515a44f107f7367d01e**,
[chain](overlap_connected_chain_dec24.md)
**0f97ff1b86da79fd7b2868eb49d08a9add5ae502**
and [analytic](overlap_connected_analytic_dec24.md)
**eafce2000281b40f1dd16b5f60b8d02ae76ae5fd**.
Checked the Schur sum on expected block norms, support of
the sitewise envelopes, decreasing $ah_0$, compatible frames
through skipped levels and the compression of all births from
width three. The raw powers restore $a(\min(h,h')-1)/2$ on
the physical columns. The analytic norm has the required
ordered-block factorials and the complex transpose. Fixed
gauge derivatives hold on narrower strips. The reviewer ran
the Legendre, aligned and terminal contact suites and two
independent exact stdin tests, 77,672 checks in total for
the latter. These included unrelated frames, shared descendants,
complex Pfaffian pullbacks and complex tilts.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review.**
[Legendre](overlap_connected_legendre_dec24.md)
**a2bfba4b2d775681bc3b094bfcc6cf0092dcf511**
at **09436679374db7b07d8428c6a139f8002da8555b**.
Checked the signed December 7 convention, the ball with
$C_0=3(1+1/\sqrt3)^2$, composition without a dimension
factor, the two-sided inverse and the positive quadratic
remainder. The physical input substitution gives the
sandwiched contact. The two defects have the extra derivative
and the negative Euler term respectively. The reviewer
verified 14 links and six pins, compared the four prior fixtures
byte for byte and ran 68 independent rational-complex checks.
Those included two simultaneous resolutions, complex tilt,
an active positive-mass quartic and the fourth power.
The physical substitution alone controls the raw output.
The separate level calculation below specifies its rescaling.

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit.**
At **52a0855208233282c47ba6d0eca3ee82e1acb009**,
[steps](overlap_connected_steps_dec24.md)
**d0e8556312db7ea86db3d0da65347171a669ffef**
and [dual](overlap_connected_dual_dec24.md)
**52f1cda49c57e6e03d0637789a07752191814ab0**.
The triangular factor annihilates the later microscopic lifts.
The noncontact vertex depends on the first field and its
gradient has no later outputs. The physical axial error has a
maximum over levels. A joint square sum would require more.
The two left derivatives in the joint inverse have the stated
signs even with a singular ordinary Hessian. At zero the
equation identity keeps the four required $\sqrt a$ lifts.
The positive bounds in dual (3) apply at one width at a time.
The reviewer ran three earlier scripts and 91,674 independent
exact stdin checks, including 511 nonempty level selections,
a square sum countercontrol and four-dimensional kernels.

## 3. Author replay

Used Python 3.13.2, SymPy 1.14.0. From the repository root
I extracted the following scripts at the proof and test pin
with git archive, preserving the directory structure. Additional
inputs were the paired Wilson clover script in the neighboring
November transfer directory, check_local_mass_full_output.py
and full_source_legendre_axial_dec07_checks.json. For example
the new test and its sibling can be replayed together with

    rev=ceb60268846c6661c312c2cdcdc80bc9e78dec48
    d=n1/research/overlap_adjoint_20261205
    tmp=$(mktemp -d)
    git archive "$rev" "$d/check_overlap_connected_dec24.py" \
      "$d/check_full_source_legendre_axial_dec07.py" | tar -xf - -C "$tmp"
    python3 -I -B -W error "$tmp/$d/check_overlap_connected_dec24.py"

The same Python command on each extracted file gave the
following controls. The Legendre output was compared with
the pinned JSON by cmp.

| File | Passed |
|---|---:|
| [check_overlap_connected_dec24.py](check_overlap_connected_dec24.py) | 8,309 |
| [check_full_source_legendre_axial_dec07.py](check_full_source_legendre_axial_dec07.py) | 4 identical fixtures |
| [check_physical_gluino_equation_contacts.py](check_physical_gluino_equation_contacts.py) | 3 matrices, 18 intervals and Casimirs |
| [check_surplus_chiral_equation_hierarchy.py](check_surplus_chiral_equation_hierarchy.py) | 1,024 |
| [check_overlap_joint_dec24.py](check_overlap_joint_dec24.py) | 37,207 |
| [check_overlap_clover_dec23.py](check_overlap_clover_dec23.py) | 7,347 |
| [check_overlap_thermal_probe_dec24.py](check_overlap_thermal_probe_dec24.py) | 42,653 |
| [check_overlap_massless_dec23.py](check_overlap_massless_dec23.py) | 28,211 |
| [check_overlap_terminal_contacts_dec15.py](check_overlap_terminal_contacts_dec15.py) | 1,382 |
| [check_aligned_terminal_sources_dec12.py](check_aligned_terminal_sources_dec12.py) | 85,419 |
| [check_overlap_current_split_dec24.py](check_overlap_current_split_dec24.py) | 8,871 |

New checker blob **2db16434132361b6203a54d75d7d9697b22e1a66**.
It includes the two-copy and common-profile negative tests,
the midpoint example, 6,561 framed grandchild paths, the
undivided charged quartet, and the actual axial defect and
Legendre error with nonzero mass and a complex gauge tilt.
The small matrices represent finite algebraic fixtures.
No uniformity follows from their dimensions.

Main advanced by [PR 808](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/808)
to **2733e591e5b31b8fbfb117ef4c6cbf5edeaba22d**.
Merged without a change to the proof files at
**9299cb6ca8069eb67325ff04daea5cba2e065d92**.
The factorial test there passed 2,304 and 18 cases.
It still requires a lower bound in the actual shifted law.
No reciprocal proved here supplies that scalar comparison.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.

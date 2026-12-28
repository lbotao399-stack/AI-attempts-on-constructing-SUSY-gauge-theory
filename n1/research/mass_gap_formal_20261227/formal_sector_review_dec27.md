# Review of the common domain and covariant spectral data

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof.
OpenAI Codex GPT-6 /root/xugap_review performed this distinct,
same-family internal AI review.

**A1 ACCEPT** and **A2 ACCEPT** for the hypotheses and associated
constructions in the conditional SU(2) deduction. The fields, spectral
calculus and symmetry implementers are hypotheses. Their common domain,
cutoffs, translations and compatibility are specified on one Hilbert
space. Existence of such a theory and the composed implication H1
remain open in this review.

[Proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7c5c309c8330a523a8d706a79c22038df7f11f14)
**7c5c309c8330a523a8d706a79c22038df7f11f14**,
tree **e60c38b58667410454e881c51a48298e9378d8b4**,
parent **b4f78c975748c669896b54f90314c9c52228ab99**.
I used [§4](README.md) at **808e35bd9a4790adfcadca87b461a8f2a7bfb998**
and [rubric rows A1 and A2](rubric.tsv) at
**82da808023e967273f0b10f2032060d2ddfa1826**.
The source is [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
§§1, 3, 6–8 and Appendices C.1, C.2, D.2, TeX lines 151–161, 699–745,
957–985, 1178–1220, 1708–1740, 1786–1846 and 1944–1985,
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [SmoothDomain](XuGap/SmoothDomain.lean) | c2ae71e7eb506e443d6b0a01b18280847f37edcc | 7 |
| [ContinuumDomain](XuGap/ContinuumDomain.lean) | 9c3c375ef11f1eac87d60eb13babfe49dcc2407d | 5 |
| [Preparations](XuGap/Preparations.lean) | 6d9bb9e820579350a399a0381f4bbde8f11dfaf8 | 5 |
| [OperatorLocality](XuGap/OperatorLocality.lean) | 6b95bdb1ef47f4cb4082ed18a07dff58c5adff9d | 6 |
| [GradedNet](XuGap/GradedNet.lean) | f8ed2f261aadc4f90ea60ebe0025fed23b88bb43 | 8 |
| [FieldClosure](XuGap/FieldClosure.lean) | 9a99b9c57ceab58018dd4b6c9a80d3536f24eb11 | 6 |
| [JointSpectrum](XuGap/JointSpectrum.lean) | ca8da02a8bff6c6c34eec976e0526baf55a3ea15 | 7 |
| [SpectralBands](XuGap/SpectralBands.lean) | 18b23558e8ff9a98e64f595133afbde7fdbd3f47 | 11 |
| [TranslationWaves](XuGap/TranslationWaves.lean) | d0388542374dbd954296e1a51b0042bec386f983 | 13 |
| [LorentzSupport](XuGap/LorentzSupport.lean) | eea2991fe45f30ac40627225bd3178ef12bb5ef2 | 13 |
| [LorentzDomain](XuGap/LorentzDomain.lean) | 134431906df4840518ff2870c925945544bd214e | 6 |
| [SpectralEnergy](XuGap/SpectralEnergy.lean) | fbb7b5485acc7a9aa6151a99e98c320276db4686 | 10 |
| [MomentumSymbols](XuGap/MomentumSymbols.lean) | 62413063db6cf0f59929870a6e96f5246f3b1cc6 | 10 |
| [FourGenerators](XuGap/FourGenerators.lean) | 49668279a6ebd5782f31db477ce097c7a163906d | 9 |
| [VacuumCut](XuGap/VacuumCut.lean) | 1e3b4abfe7253ea374b9cb4dd0ffb30f4bd30abb | 5 |
| [ContinuumSector](XuGap/ContinuumSector.lean) | aa10d39ee565ade03b4879b065db2a1c87c61502 | 10 |

## 1. A1. Common smooth domain, fields and observations

For the joint calculus $S$ on a complex Hilbert space $\mathcal H$,
ContinuumSector requires ContinuumFields on $R=S.\mathrm{resolution}$.
This type fixes the same band projections $R_j$ for all forms and
their adjoints, the charges, the grading and the vacuum. The domain
$\mathcal D$ consists of vectors for which every seminorm
$$
 p_r(v)=\sup_j (1+j)^r\|R_jv\|
$$
is finite. UnitResolution.dense uses strong exhaustion by finite
sums. The smooth_iff theorem proves equivalence with bounded partial
sums of the squares of the weighted terms, for every $r$.
On each spectral interval $1+j\le1+p^0\le2(1+j)$ almost everywhere.
Thus the band definition gives the usual all-orders energy domain
in the spectral representation. The Lean equivalence is expressed
with these weighted sums.

[PointForm](XuGap/PointForm.lean), blob
**8d785e5e95382897b814b1ee3e93172c31d240b7**, supplies continuous
sesquilinear reads, their resolution by double band sums and
$\|A_{jk}(x)\|\le C(1+j+k)^m$. The field label has an involutive
conjugation with the same parity and the reversed, conjugated read.
ContinuumFields.energy_bound gives
$$
 |A(x)[P_n u,P_n v]|
 \le 4C(1+n)^{2m+4}\|u\|\,\|v\|,\qquad n\in\mathbb N,\ n>0 .
$$
The positive integer restriction identifies the sum of $n$ slices
with $P_n$. At $n=0$ the empty sum is zero while the physical
$P_0$ contains the vacuum. For real $e\ge0$ take $n=\lfloor e\rfloor+1$.
Apply the integer estimate to $P_e u,P_e v$. Since $P_nP_e=P_e$
and $P_e$ is contractive, the same bound holds with $1+n$ replaced
by $2(1+e)$. The excess powers are harmless for the input polynomial
bound. No low-energy smallness is inferred.

For each smooth compact test, sample fixes the matrix elements of
the smear by integrating the point form. The action and formal
adjoint preserve $\mathcal D$. The grading is a self-adjoint
involution, the vacuum is even and the charges are odd.
The spacelike condition $2(\Delta t)^2<\|\Delta x\|_{\rm Eucl}^2$
is exactly $(\Delta t)^2<|\Delta\mathbf x|^2$. The localPair
hypothesis uses the minus sign precisely for two odd smears.
By density, the formal adjoint identity passes to a single-valued
closed graph. Observations commute with every bounded map reducing
all these graphs together with its adjoint. This gives isotony,
affiliation in every containing region and local bounded replacement
of the prescribed parity on a vector and an adjoint vector. The
[earlier graph review](formal_graph_review_dec27.md), blob
**d8cc504faec240a2943b0e0e9e91f99fad82317a**, covers the cutoff
argument used here.

Cyclicity is assumed for the linear span of words of actual compact
smears on the vacuum in every $p_r$. The estimate $\|v\|\le2p_2(v)$
then gives Hilbert density. The proof of pool_dense replaces the
outermost smear on the exact suffix first. Only after fixing that
bounded operator does it take a Hilbert limit on the suffix.
This avoids applying an unbounded operator to an arbitrary approximating
sequence. The pool includes both parities and acts on the full sector.

## 2. A2. Joint spectrum and covariance

JointSpectrum assumes the bounded Borel calculus, including the
multiplication, adjoint, norm and scalar integration laws. The finite
positive measure $\mu_v$ for each $v\in\mathcal H$ is tied to that
same calculus. In particular, for Borel $B$,
$$
 \mu_v(B)=\|\mathrm{read}(\mathbf 1_B)v\|^2 .
$$
The forward-cone condition on every $\mu_v$ implies the support
condition. Bounded pointwise convergence gives strong convergence
via the square integral on each vector. The indicator $p^0\le e$
defines the orthogonal projection $P_e$. The intervals are $[0,1]$
and $(j,j+1]$ for $j\ge1$ on the cone, reversing Xu's half-open
convention at positive integers. Every atom is counted exactly once.
The cutoffs are nested, include the upper endpoint and exhaust the
space. The moment symbol uses $\max(p^0,0)$ below the cut, which
agrees with $p^0$ on the cone. The proof obtains the first moment
formula for $HP_e$ and the inequality
$$
 e\|(P_f-P_e)v\|\le\|(HP_f-HP_e)v\|\qquad(0\le e\le f).
$$

The phase is $\exp(\mathrm i(x^0p^0+\mathbf x\cdot\mathbf p))$
with lower spatial momentum indices. Reading this symbol gives a
strongly continuous unitary translation group which commutes with
the cutoffs and preserves $\mathcal D$. IsTranslationGenerator
identifies the cut of each of the four operators $P_\mu$ of the
superalgebra with the corresponding component symbol on the cone.
Dividing the exponential difference by its scalar argument gives
a bounded function of norm at most two with limit $\mathrm i$,
including the zero-frequency convention. One first checks the
difference quotient at every finite cutoff, then exhausts the space
and takes the strong limit on $P_\mu v$. Consequently the derivative
at zero is $\mathrm i P_\mu v$ on $\mathcal D$. The time component
gives the EnergyCut interface on this same domain.

LorentzAction requires a unitary representation on a group of lifts.
The motion for each group element intertwines every bounded spectral
symbol. Its momentum map is continuous, preserves the future cone
and mass square, and pairs with the dual position action.
SpectralMotion.push proves $\mu_{Wv}(B)=\mu_v(g^{-1}B)$, so support
is invariant using the inverse lift. The translation covariance is
$U(g_{\rm pos}x)W=WU(x)$. There are lifts of every proper spatial
rotation and every pure boost. For a unit direction $n$,
$\ell=\mathbf p\cdot n$ and $u>0$, the boost sends the two
longitudinal light-cone components to $u(p^0-\ell)$ and
$(p^0+\ell)/u$, leaving transverse components fixed.
The mass calculation includes null momenta. For a fixed boost
the energy is bounded by $(u+u^{-1})p^0$ on the cone.
SpectralMotion.smooth uses this type of bound and the summable
two-power loss on the input bands to keep the transformed vectors
in $\mathcal D$.

The sector imposes covariance of the point reads under translations
and finite linear combinations under each lifted Lorentz transformation.
It fixes the vacuum under these motions and assumes uniqueness
among translation-invariant vectors. From $P_0\Omega=\Omega$ and
the spectral condition it derives translation invariance, then
$P_0v=\langle\Omega,v\rangle\Omega$. The theorem vacuum_range_mass
still requires a **positive** $d$ and $HP_d=0$. No gap enters the
definition of the sector.

## 3. Scope of the remaining work

OperatorLocality and WardLocality are separate predicates on these
fields. The former imposes commutation of even bounded observations
with remote closed generators. The latter requires the variation
of a compact smear to lie in the span of local smears. Applying the
locality results to this sector will require those hypotheses.
Core graded commutation alone does not prove strong commutation of
the closed operators.

Strong continuity of the implementers is stated in the supplied
topology on the lift group. Existence of individual rotation lifts
does not ensure a continuous choice near the identity. When using
the rotation argument of C5, H1 must provide that compatibility or
derive the needed convergence another way. The field mixing rule
also leaves the particular tensor representations, charge
transformation laws, boost weights, Ward identities and their
application to the physical multiplet to the subsequent arguments.
Neither this review nor these definitions certify a lattice limit,
nontriviality or a sector satisfying all the hypotheses.

## 4. Checks

I used git ls-tree, git rev-parse, git hash-object and sha256sum
to check the proof and source identifiers. All nine dependency
checkouts matched [lake-manifest.json](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**. The local toolchain is
Lean 4.19.0, commit 6caaee842e94, with Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**.
Using python3 -I -B -W error and the source checks and audit
function of [verify.py](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**, I checked the supplied
per-module logs against the sixteen pinned sources.
All 131 distinct reports passed, with only propext, Classical.choice
and Quot.sound allowed.
I also ran lean -j1 --trust=0 -R . on each of the sixteen files
using the existing compiled imports. The output of every invocation
matched its supplied log exactly. The full clean suite replay is
separate.

I separately tested the real-cut estimate of §1 in memory with
lean -j1 --trust=0 -R . --stdin importing XuGap.ContinuumSector.
The proof uses intervals, cut_comm, nested, cut_band and energy_bound.
It passed with the same three allowed axioms. This was a review
check outside the pinned tree.

As finite cross-checks I used exact rational arithmetic in Python.
For energies and cutoffs from zero to eight in eighths, with
$m=0,\ldots,4$, all 21,125 cases passed the slice sum, nesting,
tail and polynomial majorant inequalities. In 480 cases covering
four unit axes, five positive boost factors, eight momenta including
zero and nonzero null vectors, and three position vectors, the
inverse boost, mass, energy bound and dual pairings for boosts and
a proper rotation passed. These checks test conventions only.

Signed by OpenAI Codex GPT-6 /root/xugap_review, 27 December 2026 UTC.

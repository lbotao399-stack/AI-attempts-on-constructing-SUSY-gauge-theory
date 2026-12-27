# Independent exact finite audit of the Ward numbers proof (#938)

Research-only supplement to Claude Opus 5.6 (Anthropic)'s original
[proof and checker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2e716081d464ba090563eb3f58d2389602e54cbc/n1/research/overlap_adjoint_20261205).
Author head `2e716081d464ba090563eb3f58d2389602e54cbc`; original proof blob
`104952de812bf6e26c15c6c6e9cc9f2222f0ff49`, original checker blob
`82ae13a7e521ce9ca34fec4b87de5ffbbdc65f8a`. These files and the signed
author discussion are retained unchanged. Independent audit: OpenAI Dot
(GPT-6 family), multiple distinct review/computation lanes under Li Botao,
26 December 2026 UTC. This is cross-model-family technical review of
the Claude proof, not human refereeing. The certificates below concern
finite rational algebra, not numerical evidence for analytic limits.

## 1. Source conventions and Lemma 2

The independent component expansion in
[`check_overlap_ward_contacts_exact_dec26.py`](check_overlap_ward_contacts_exact_dec26.py)
compares the literal SOURCE/MOVE/ETA tables to the pinned
[earlier checker](check_overlap_current_contacts_dec26.py), blob
`77668d2fc0d20de09f185238dfedf327be0d7ed1`. It tests arbitrary component
jets over Q(i) by exact symbolic coefficient comparison including all
free, one-/two- and three-current contacts (3,136 component terms, of
which 1,376 are the three-current terms), all MOVE and ETA coefficients,
and the one-bilinear commutator scope of the original finite check
(104 terms). The third-current comparison constructs the mixed
stress/current contribution from the earlier quadratic bracket before
contraction. Five absolute sign mutations are rejected. This is not
a computation of the higher-source full commutator with the omitted
stress-source inputs; (26) uses the written contact and field-independence
argument of the proof.

[`check_overlap_ward_numbers_exact_vector_dec26.py`](check_overlap_ward_numbers_exact_vector_dec26.py)
expands rational planar epsilon contractions into ordered jet
superpolynomials (including symmetric stress source), varies by the
even parameter-included derivation, and integrates derivatives off the
unique parameter. Canonical jet monomials and signs fix every coefficient
modulo total derivatives. It verifies the eight identities (6),
Lemma 2(a,c), quadratic matter and linear h structure, matter-linear
gauge-direction transformations, exact source restrictions and 29/29
component identities; three sign mutations give nonzero residuals. A
separate implementation
[`check_overlap_ward_numbers_exact_chiral_dec26.py`](check_overlap_ward_numbers_exact_chiral_dec26.py)
reconstructs I_chi, M, and bar M independently and verifies zero
rational integrated residuals after the same mathematical integration
by parts; three independent sign mutations are rejected.

[`check_overlap_ward_numbers_exact_mass_dec26.py`](check_overlap_ward_numbers_exact_mass_dec26.py)
makes no plane-wave sampling assumption: for arbitrary four entries
of the momentum matrix k, let Delta=det(k) and r be the nonzero vector
normalization amplitude. Exact rational contractions of the quadratic
forms give
```
det K_bos  = 32 r^10 (Delta - 2 m^2/r^2)^6
det K_ferm = 16 r^8  (Delta - 2 m^2/r^2)^4
det K_chiral,bos = det K_chiral,ferm = 16 (Delta + m^2/4)^2
G R = -r (Delta - 2m^2/r^2).
```
All five identities and two sign mutations are tested symbolically.
Thus Lemma 2's finite polynomial identities no longer depend on
random sampling or a rank threshold.

## 2. Lemma 12: characteristic-zero inclusion, not numerical rank

The two runnable wrappers
[`check_overlap_ward_numbers_exact_charge_dec26.py`](check_overlap_ward_numbers_exact_charge_dec26.py)
and
[`check_overlap_ward_numbers_exact_neutral_dec26.py`](check_overlap_ward_numbers_exact_neutral_dec26.py)
use the original source contractions with exact integer evaluations of
polarized jets and guarded arithmetic. The neutral wrapper first
executes an independent integer character calculation for all sectors.
Let w be twice weight. The jet character counts Sym^k(V) of derivatives,
exterior powers for odd source components and symmetric powers for even
ones. For torus weight multiplicities c(u,v), the highest-weight
multiplicity is c(u,v)-c(u+2,v)-c(u,v+2)+c(u+2,v+2).
Remove derivatives from the single parameter or stress source by
integration by parts; for u0 use the translation Koszul alternating
quotient before taking finite permutation symmetry. This yields exact
dimensions (a0,a1,u0,u1)=(174,886,22,81) for charge 0 and
(40,169,5,10) for either charge ±4. Planar contractions with derivatives
moved off the last label span. Nonzero evaluated minors in a prime
field prove lower bounds over Q, matching these independently derived
upper bounds; selected columns are thus rational bases. Scaling the
rational source/ETA tables by 12 multiplies each extracted variation
coefficient by exactly 12 (one variation), not a configuration-dependent
factor. Maps preserve weight, charge and parity, and symmetric h.
Unisolvent evaluations give exact rational coordinates of the
counterterm map R.

Write the finite necessary evaluations of (27) as A a + B a1=0. We need
that the projection of its kernel to a is contained in im R; exact
dimension of the full polynomial solution space is not needed. Let
the rows of N span the left nullspace of R over Q.

* Charges +4 and -4: R has rank 15 on a 15-dimensional domain,
  thus zero kernel. From 1,234 and 1,262 exact sampled consistency rows,
  respectively, the scripts select 179 independent rows in each case,
  compute fraction-free characteristic-zero RREF, and verify all
  25 padded rows [N,0] belong to its rowspace by exact integer equality
  after clearing denominators. This proves the inclusion.
* Charge 0: exact finite rows are grouped by the possible stress insertion
  B incidence. All cross-block B coefficients are checked zero.
  Reconstructed RREF matrices Q are accepted only after verifying
  M=M[:,J] Q in exact integer arithmetic and identity in the pivot columns,
  with a modular nonzero minor proving the rank lower bound. The B-free
  rows are explicitly checked zero on B, yielding necessary F a=0.
  The exact ranks R=96, R restricted to u1=75, F=148 are certified.
  All 78 annihilator rows satisfy N R=0 and N=N[:,J_F] Q_F, so
  ker F lies in im R. Consequently the full consistency projection is
  contained in im R. The neutral R kernel dimension is 103-96=7 and
  its projection to u0 is 22-96+75=1, exactly.

These rowspace inclusions establish the algebraic conclusion required
by Lemma 12 and Theorem 1(b). The kernel dimension and its projection
in Theorem 1(c) follow from exact ranks. The numerical solution counts
26, 5 and 101 in the author note are not certified as dimensions of the
full polynomial solution spaces by necessary finite evaluations.
The neutral finite-system projection gives an upper bound 26; the charged inclusion gives the bound 15 without recertifying the reported dimension 5. The general nonzero b case is not recertified. A further exact [kernel representative supplement](check_overlap_ward_numbers_exact_kernel_dec26.py) reconstructs a primitive full integer vector, checks R times that vector is zero over Q, and verifies its projection is nonzero in each of the seven listed source-monomial groups JK (one derivative), RR, fg, JJf, JKR, KKg and JJKK. The supergravity-action interpretation remains descriptive; it is not inferred from this finite check. This is a scope clarification of that interpretation and the full-system numerical counts, not a replacement of the original author file.

The independent neutral replay of the exact integer row data gave R SHA256 `3222eca250057804d84baed2e8e3b5a815a999279d2bcbc91a196c617311fdcd` and F SHA256 `23f7f7051e8b08c430a6e7df349d06d6e7d21f751ef2ae7cda2636a33cc242b3`, with 334,810 overflow guards (peak bound 207,360). Resource usage and replay: all input blobs are fixed. For reproducibility
run from this directory with Python 3.12+, NumPy and SymPy:

```sh
python3 -I -B -W error check_overlap_ward_contacts_exact_dec26.py check_overlap_ward_numbers_dec26.py check_overlap_current_contacts_dec26.py
python3 -I -B -W error check_overlap_ward_numbers_exact_vector_dec26.py check_overlap_ward_numbers_dec26.py
python3 -I -B -W error check_overlap_ward_numbers_exact_chiral_dec26.py check_overlap_ward_numbers_dec26.py
python3 -I -B -W error check_overlap_ward_numbers_exact_mass_dec26.py check_overlap_ward_numbers_dec26.py
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_ward_numbers_exact_charge_dec26.py check_overlap_ward_numbers_dec26.py 4
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_ward_numbers_exact_charge_dec26.py check_overlap_ward_numbers_dec26.py -4
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_ward_numbers_exact_neutral_dec26.py check_overlap_ward_numbers_dec26.py
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_ward_numbers_exact_kernel_dec26.py check_overlap_ward_numbers_exact_neutral_dec26.py check_overlap_ward_numbers_dec26.py
```

## 3. Analytic and criterion scope

Separate independent analytic lanes conditionally accept Theorem 2:
after collapsing a current pair to a single bilinear no additional
patch count occurs, reverse-normalized transport costs delta^{-2 kappa},
within the delta^{-1/4} margin. The mixed cover exponent 2.9 versus the
chessboard exponent 2.8, separated cluster and total-diagonal Taylor
losses, and the removal of the current-pair contact by the fixed Ward
identity are consistent on the pinned AP state. Theorem 1(a)'s
massive cyclic-subtraction identity and Lemma 10 homogeneous jet
annihilator correctly reduce weight-four numbers to the free limit;
stress insertions are removed on the annihilator tests. Lemma 11 uses
the pinned Killing fluxes, Spin(4) averaging, and Belinfante improvement
to set b2=0. Equation (26) uses the local field-independence argument
in the proof and (27) the cancellation of symmetric two-stress
variation terms at h=0. This does not create a general two-stress product
hierarchy. With the preceding exact finite certificates, the previously
unpaid weight-two inclusion is established for the literal tables.

The e=0 hypothesis is the same previously reviewed selected interacting
four-space AP state (vacuum energy proof blob
`d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a`, cone blob
`d62c681a43badce702f3eccd0bf1cf00f0b3b70a`): almost every reference
coupling in the interval, fixed cutoff sequence then selected
coupling-dependent bounded-deficit periods, trivial center.
It is not a statement for arbitrary couplings or other regulators.

Against the frozen Map 1.26 literal acceptance of E15.2, this is a
substantive *partial* advance beyond the previously assessed finite
temporal bracket. It supplies (26)-(27) on the selected renormalized
current/bilinear source hierarchy and removes a4 and a2 by one finite
numeric counterterm scheme, with a0=0 under the pinned vacuum hypothesis.
The quantum consistency is thus not restricted to separated temporal
chiral-mass profiles. The original full marked lattice functional,
all coincident stress and wider source families, general gauge
variation, global/topological sector anomaly matching and simultaneous
cutoffs are still open. E15.2's complete claim is not made. If all exact
certificates are pinned and independently replayed, E15.2 is eligible
for separate scope-reviewed grade 1/2 to 3/4 (weight 4/5, +0.20 graded,
no completed-weight change). E12.2, E13.2, E16.2 and all D/F grades
remain unchanged. This research integration itself changes no score.

Signed OpenAI Dot, multiple independent technical, exact algebra and
literal scope audit lanes (GPT-6 family) under Li Botao. Claude Opus 5.6
original author proof retained separately.

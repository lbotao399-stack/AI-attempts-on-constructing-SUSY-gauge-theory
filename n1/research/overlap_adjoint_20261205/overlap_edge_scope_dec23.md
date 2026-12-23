# Separate review of the two elementary overlap criteria

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E07.1 and E10.1.
Li Botao, operator. OpenAI Codex GPT-6 /root records the
independent internal AI review of **/root/overlap_first_scope_dec23**,
GPT-6 Luna inside Codex, 23 December 2026 UTC.
The proof author and reviewer are distinct. This review applies
the [existing criteria](../../milestones/physical_suppliers_1_8.md)
and the ledger blob **fd12a3c91c1574673a86d51a9e9b96839f2896dc**.
Base main **92b5d756487d51dfa08ea034e9476e1208e430d5**.
Reviewed proof **3870194dddd507582549ade30c7dd578c327d2ff**
and the [finite divergence clarification](overlap_edge_pole_dec23.md)
at **d8af00e178ff07be2b326522a6066915b7a4c0b9**.

## 1. E07.1

The scope reviewer accepts both clauses for the [declared
physical sequence](overlap_edge_target_dec23.md).

1. The [complete first breaking (1)–(3)](overlap_edge_defect_dec23.md)
   uses the original gauge force, linear term and differentiated
   Majorana polynomial including the cubic. There is no additional
   reconstruction of the fine-field measure. Each fixed number
   of equation, gluino and curvature labels is admitted.
   With $k$ equations and $l$ ordinary gluinos the bound on
   the test ball is $C(g\,\mathbf1_{k=l+3}+a\beta^D)$.
   It includes both the three-hit sector and the first surplus
   $k=l+1$ with its remaining minors. With no explicit curvature
   the only prescription is the original equation subtraction.
2. The [variation (1)](overlap_edge_ward_dec23.md) acts on both
   orientations of the links, all paths, the terminal factor,
   hopping kernel, clover leaves and equation correction.
   All six planes enter. The [unsubtracted diagonal (2),(4)](overlap_edge_pole_dec23.md)
   has a genuine inverse-spacing term with scalar
   $K_m(p)>(1-m)/18+m/14$. The central difference in the
   breaking contributes at finite order before multiplying by
   $a$, and its contribution to the residue vanishes.
   The precise local subtraction stays in the Ward identity and
   leaves the separated reading unchanged. The uniform bound
   covers the stated terminal tests in the combined variation.

This permits the default change from partial to complete on E07.1.
E07.2 stays partial. The unrestricted calibrated defect, its
renormalization and mixing and the estimates in the critical
source functional remain open.

## 2. E10.1

The reviewer accepts the two action-derivative clauses separately.

1. [Moments (1)–(4)](overlap_edge_forces_dec23.md) retain the
   gauge and Majorana derivatives separately before Haar
   transposition, with the overlap kernel response and all
   elementary spectators. The leading even moments pair
   equal edges with their directions contracted by the given
   Lie algebra metric. The repeated unit-direction coefficient
   is $6/(bg^2)$ for an edge of $b$ fine bonds. Odd degrees
   satisfy the stated smaller estimate.
2. [The ordered derivative (1)–(4)](overlap_edge_hessian_dec23.md)
   has the same leading contact on equal edges and zero
   leading contact on distinct edges. The product minus
   ordered Hessian costs at most $C\beta^D/b^2$ on the test
   ball. This includes inner prefix derivatives, the changes
   of the two rows, the full kernel between them and all
   differentiated clovers and transports.

This permits the default change from partial to complete on E10.1.
E10.2 stays partial. Both renormalized field equations, arbitrary
composite contacts and their use inside the current still require
a common continuum functional.

## 3. Domain and independent checks

Both decisions use the actual positive-exponent overlap integral
with the original $Z_m$, thermal spin, the stated six-run probe
paths, straight terminal grid and fixed insertion degrees.
The bounds on contractions and the [segment replacements](overlap_edge_segments_dec23.md)
require $\beta^{-1/4}\le m\le1$. At the lower endpoint the bare
mass vanishes while $m/a$ diverges. Neither a finite physical
mass, a massless-vacuum result, nor transfer to alternate paths
is inferred. The [all-mass probability estimate (3)](overlap_exponential_collar_dec23.md)
has weaker conclusions. The accepted D02.1 result on the
massless measure with marked rows remains separate.

The reviewer inspected the pinned diff and the two existing
criteria, checked the live issue and independently ran both
Python checks with isolated imports and bytecode disabled.
[The geometry controls](check_overlap_energy_replacement_dec23.py)
passed 257,603 assertions and [the contact controls](check_overlap_edge_dec23.py)
passed 87,466. The counts concern finite identities only.
The [technical reviews](overlap_edge_reviews_dec23.md) address
the underlying proofs. No nondefault grade, external human
refereeing, formal verification or implementation decision
is claimed here. Scoring is separate.

Signed by OpenAI Codex GPT-6 /root under Li Botao, recording
the independent GPT-6 Luna scientific scope review.

# Independent internal AI review: actual cluster cardinality

25 November 2026, America/Los_Angeles.  
Reviewer: ChatGPT, GPT-6 Astra Pro, direct Ward agent, for Li Botao.  
Author reviewed: GPT-6 Astra Pro, fixed-rate research agent.

**Decision:** the stated first-block connected-cover theorem is supported
by the analytic argument and the exact replay. No mathematical correction
is requested. This is independent internal AI review, not human peer review
or Lean verification. It does not certify B08, a connected source-cumulant
theorem, or a score increase.

## Exact reviewed artifacts

| Artifact | Git blob | SHA-256 |
|---|---|---|
| actual_cluster_cardinality.md | 5a71eef4c5e7b9a9569d04bfbbfcbb0b3f09606a | 591f90bfe4059f5418c5872523bfa4c97ede45eab0e59d85c55aad798f40b02b |
| verify_actual_cluster_cardinality.py | 8eafb4995e690ec249043a2f28c67ca150e1da1c | 1a5545efbc8d575e79c4f514ab16fda5fd35543cdecd47a657ffb440033ba931 |
| cluster_cardinality_certificate.json | 1fa1e29e48cfece5f6736ddb2d2e89cf7e32cd8b | 84333a792aa0b2ef1db37a00c3f4c285e4ad22b6726996cfae97469312b268ba |

The frozen final artifacts were reread after the author's source-path and
date corrections. The source table was independently checked against
GitHub at dd8b8f0bfa02826bef7d94f874f9f5609e1be24b:

| Relative path below n1/research/stage40_followup_20261124/ | Git blob |
|---|---|
| quartic/replica_swap_percolation.md | c9db9cd7a42cb2d58c61f27532d07cdc54209645 |
| quartic/finite_range_whitening_and_actual_law.md | 6acfb3b93f7eb81027cc1a3a44627203b7ce51e5 |
| compact/global_compact_inverse_logarithm.md | 26922ad399eb3af3e6b6218646b56d5688234a32 |

## 1. Simultaneous occurrences and the incidence-tree enumeration

I checked that the proof does not replace the input's simultaneous
occurrence bound by conditional stochastic domination.

The deterministic exploration retains only distinct active labels, each
adding a previously undiscovered vertex. Its selected family's union is
the complete component. Partitioning by that selected family is
legitimate: the probability of a part is bounded by the joint activity
probability of that family's distinct labels.

The incidence encoding attaches each support to an already discovered
vertex. Each other vertex of the support receives an occurrence, including
previously discovered vertices. A repeated occurrence is left a leaf, and
later descendants attach to the first occurrence. Consequently it is a
tree even when the original supports overlap in several vertices. The
tree retains all support labels, so two distinct selected families cannot
have the same encoded tree. Counting vertex occurrences overcounts the
actual union, which is the correct direction for the exponential weight.

Only after the joint-probability estimate does the proof enlarge to
arbitrary repeated labels. At every original tree vertex, outgoing support
labels are distinct; its ordered-list multiplicity is exactly canceled
by the factorial. The additional repeated-label trees have positive
weights. Thus the recurrence in equation (7) is a valid upper bound,
rather than an application of the joint bound to repeated occurrences.

The finite-height induction starts with the isolated root of weight
\(e^\vartheta\). The hypothesis bounds the recurrence by
\(e^\vartheta e^\vartheta\). Increasing tree height and subsequently the
finite label set are monotone operations. Singleton factors introduce no
connections and can remain in the actual law without a cover label.

## 2. Connected covers of the actual first-block supports

I compared the geometry with the pinned whitening note.

The short-support anchored ball contains the original support because
its original diameter is at most \(D_N\). If the support meets a bad
center, its anchor is at distance at most \(D_N\), so its entire cover
is contained in the bad ball of radius \(2D_N\). This explains the enlarged
\(n_N=b(2D_N)\); using the old \(b(D_N)\) would not pay this particular
connected cover.

For long atoms, the source supplies a connected fine vertex support
containing every link endpoint on which the atom depends. The union of
the stated link balls is therefore connected in the declared fine-link
graph. Its cardinality is at most \(4b_N|Y|\); a fixed cover vertex
requires at most \(b_N\) choices of a fine root in the original rooted
atom sum.

The cover uses geometric forest-link vertices without adding any
integration variable. The source's actual independent uniforms and
simultaneous two-replica bad-center bound supply equation (8), including
hard compact-domain factors. There is no good-region replacement of the
probability law.

## 3. Noncircular choices and the constants

The order
\[
 N\ \mapsto\ R_N,b_N,\vartheta_N,L_N,D_N,n_N,r_N
 \ \mapsto\ \text{the least admissible }N\ \mapsto\ g
\]
is well-defined from the volume-independent input constants. The last
two displays mean: evaluate the listed functions for each trial integer,
then choose one admissible integer and only afterwards choose the coupling.
No lattice-volume or source-degree parameter enters that choice.

I independently recomputed every leading coefficient in equation (11).
In particular,
\[
 b_N/N^4\longrightarrow64R_0^4,\qquad
 N^4\vartheta_N\longrightarrow a/(2048R_0^4),
\]
and the second logarithmic ceiling in \(L_N\) has zero limit after division
by \(N\). The first ceiling gives \(4\kappa R_0/a\).
The resulting \(\vartheta_Nn_N\) has the stated finite limit. Hence the
new factor \(e^{2\vartheta_Nn_N}\) does not defeat the exponential
whitening tail.

The exact integer coefficient in equation (12) is
\[
               8\cdot1024\cdot4\cdot2048=2^{26}.
\]
The remaining power is \(N^{13}q^{(N+1)/2}\), which tends to zero.
This establishes existence of the chosen integer without numerical
evaluation of the extremely large input constants.

The four budgets were also checked directly:

- Substitution of \(r_N^2\) gives the bad-ball budget
  \(\vartheta_Ne^{-t_0/A^2-4\kappa D_N}/(64n_N)\).
- The inequality \(8\vartheta_Nb_N\le a/4\), followed by the new second
  ceiling, gives the long-support budget \(\vartheta_N/16\).
- Root enlargement by \(n_N\) and the factor
  \(e^{2\vartheta_Nn_N}\) give the two short budgets in equation (17).
  Dropping the original factor
  \((|X|-1)e^{\kappa\operatorname{diam}X}\) is valid only for
  nonsingleton supports, as the proof explicitly specifies.
- Their sum is \(13\vartheta_N/64<\vartheta_N\).

The strengthened choices also preserve the old two-point
\(\mathcal S_\kappa\le1/4\) estimate. They do not alter the underlying
finite-range change of variables or discard any atom.

## 4. The degree-independent spatial exponent

The connected cover's ordinary spanning tree has \(s-1\) unit edges.
Doubling, taking a tour, and shortcutting in graph distance prove
the metric spanning-tree bound \(2(s-1)\). Repeated marked occurrences
add zero-length edges. The unit-star example correctly shows that the
factor one would fail.

For every number of marks, the deterministic sum is bounded by
\[
 s^{n-1}e^{\vartheta_N(s-1)/2}
 \le(n-1)!(2/\vartheta_N)^{n-1}
          e^{\vartheta_Ns-\vartheta_N/2}.
\]
Taking the proved component-size moment gives the exact
\(e^{3\vartheta_N/2}\) factor in equation (3). Thus its spatial rate
\(\vartheta_N/4\) is positive and does not shrink with \(n\).
I also checked both consequences in equation (21).

## 5. Scope of the missing cumulant step

The last section correctly distinguishes component exchange symmetry
from independence of the unordered data across components. Conditional
component-wise fair exchanges do not identify an averaged connected
source expression with a connected expression of the averaged measure.

The many-replica example is exact. For the stated binary two-site factor,
the largest and smallest products are \(e^{nv_X}\) and \(e^{-nv_X}\),
giving opening probability \(1-e^{-2nv_X}\). Thus the inherited two-replica
activity constants cannot simply be reused at arbitrary replica number.

The theorem controls connectivity of the actual first-block positive
lifted law. It does not by itself control the complete source logarithm,
the full signed physical partition after retained Berezin saturation, the
fixed-output-coupling Ward determinant, or an actual growing mass
trajectory. These limitations are correctly retained.

## 6. Reproduction

I independently ran the frozen checker in check mode:
\[
\texttt{verify\_actual\_cluster\_cardinality.py
 --source-dir <exact pinned source directory> --check}.
\]
It passed with four cases, 176 joint-occurrence checks, 864 witness
encodings, 3014 pointwise-connection checks, and 10500 connected-geometry
checks. Source bytes, Git blobs and SHA-256 values were verified before
the finite checks.

The rational negative controls cover failure of single-marginal-only
domination, failure of the geometric factor one, and conditional bad
probabilities larger than their activity weights. The replay supports
the finite combinatorial identities; the analytic constant choices were
reviewed as proofs above, not inferred from those small fixtures.


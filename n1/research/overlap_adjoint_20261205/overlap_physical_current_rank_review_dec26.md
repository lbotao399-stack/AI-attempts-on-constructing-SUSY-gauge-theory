# Scientific review of the charge-two vector quotient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with
E07.2 and E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6
/root wrote the proof. I am OpenAI Codex GPT-6 /root/heat_audit,
a distinct same-family internal AI reviewer. I also reviewed
the separated equation estimates and the physical current line.

**ACCEPT [Rank §§1–4](overlap_physical_current_rank_dec26.md)**
at blob **680870b84f434651c43bf73965bf221847f8dded** under its
cited analytic hypotheses. All 15 local pins match
**c62213d54368e0cbd2280eb5635f14c600d90b79** and the working
files. Eleven match input main
**a8f4b4412fdca3f43097c42baced9ec4b06f1275**. The other four are
[Local](overlap_physical_current_local_dec26.md),
[Line](overlap_physical_current_line_dec26.md),
[Separated equations](overlap_physical_current_deletions_dec26.md)
and [Conservation](overlap_physical_current_breaking_dec26.md).
I used [the review of Local](overlap_physical_current_local_review_dec26.md)
**3f1953b7322d6cc1f82ba6664a416b536dbb7a79** and the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

## 1. Multiplicities and microscopic readings

Proper signed rotations act on the even sector through the
192-element rotation group. I computed the integer characters
of the vector and both Hodge spaces by exterior square and the
two Hodge projections. Together with the trivial character their
Gram matrix is the identity. The character of the vector times
either Hodge character has inner product one with the vector.
Hence each equal-chirality derivative stencil supplies one vector
from the alternating pair and one from the symmetric pair.
Local (2) adds two through first profile derivatives and none
from constant bilinears. This gives $4(2+2+2)=24$ dimensions.
The separated tests are closed under rotations and charge by
Local §5, so the common kernel is invariant. Averaging a splitting
gives exactness on the vector component.

Reversing the link transposes the color transport. Exchanging
the two odd letters reverses the alternating spin order with
another minus. The backward contribution is therefore the same
link expression at the preceding root, subtracted in the centered
difference. A seam sign is common to the two orientations. After
shifting the periodic sum, the coefficient of the forward link is
$$
 \tfrac12(g(o)-g(o+\mu))+\tfrac12(g(o+\mu)-g(o))=0
$$
in lattice coordinates. At constant spin the two terms of the
alternating link add, cancelling the half in the profile reading.
This leaves $a_N/\rho_N$ there. The rotation average preserves the
alternating constant stencil reading.

For (3) the first derivative of the off-diagonal overlap symbol
is $\mathrm i\gamma_\mu/2$. The projected test has zero first
correction in the tested chiral component. The root slot sees
zero on the linear test. In exact Clifford coordinates the four
equation rows have rank four after spin symmetrization at each
chirality. With the alternating rows the two ranks are eight
each. The two slots cancel $h_N^{-2}$. At identity the short
restriction loses only first moments of the undifferentiated
block expansion of Conservation §1. Its summable exponential
majorant is independent of the increasing derivative order.
Every fixed chain eventually fits. Thus the constant readings
retain a positive least singular value. The charge-two $P_3$
component is zero by covariance. In [Columns §4](overlap_schedule_columns_dec26.md)
the constant $V_4$ reading on that subspace is unchanged by
triangular inversion, since profile derivatives kill the constant
test. No increasing inverse norm is charged to this lower bound.

## 2. The internal deletion

Use [Deletions (1)](overlap_composite_contacts_dec25.md) with
[the bra correction §4](overlap_spin_repair_dec25.md)
**6bf8084a4db06129c35acf754e2be2dc60282466**. Moving $X_i$
past $DX$ supplies a minus. Left deletion gives
$$
 \partial_j(X_iW)=\delta_{ji}W-X_i\partial_j W .
$$
Thus the internal term has a minus and the exterior terms a
plus in operator units. Field order reverses both signs by
$\mathrm i^2$. For $W^{[2]}$ the matrix element of the word
alone vanishes at fixed links by [Words (5)](overlap_occupied_words_dec24.md).
The charge-zero part of $X_i(DX)_l$ also vanishes beside it.
No zero of the diagonal kernel is required. Every remaining
kernel joins the root to a separated slot. The extra undifferentiated
letter changes the bounded word degree by one. Separated equations
§§2–4 therefore give the exponential estimate in common vacuum
units, including all allowed saturated coefficients.

## 3. Increasing orders and the two limits

After counting the $L^4$ children, Columns (3) gives $L^{-1}$
on the complement through weight four. In the inverse step
the profile coordinate costs at most $L^{3-4}L=1$ before the
pre-ratio bound. The constant coordinate costs at most
$L^{4-4}=1$. Multiplying Local (8) from the left by
$\mathcal L_{N,0}$ leaves the sum of $\mathcal L_{N,s}z_s$,
with the later inverses on the left. Each term of (7) has the
last factor $C_{J_N}^2/L_N$, and each earlier factor is at most
$1/2$. Including the raw cost gives $2C_{J_N}^3/L_N$.
These choices enter before fixing the common ratios. Only now
does Columns (8) give the subpower bound on the preimage.

With $|c_0|=1$ the earlier-level errors relative to the complement
decay sum with exponent $-3/4+1/100<0$. Including the lift at
the observing level and the delayed cost at $N$, (9) is bounded by
$$
 C M_{0,N}^{-12/25}M_{0,s}^{1/2}.
$$
The special input keeps its profile read and every chain ball.
An incident physical spectator therefore forces the length in
[Products (10)](overlap_schedule_products_dec26.md). The resulting
exponential pays the polynomial costs and the sum over roots.
Collisions inside the spectator retain their subtractions. Pure
auxiliary testing takes place on the restored coefficient at fixed
observing level as in Local §4. Charge excludes a pure scalar.
The microscopic estimate also absorbs the growth of the preimage.
Consequently each fixed separated evaluation tends to zero on
the entire unit sphere of the transported image. At fixed period
a limiting orthogonal projection still has trace sixteen and
its range lies in the common kernel, by convergence on a finite
basis. This gives an upper bound of eight on the surviving dimension.

The off-diagonal spin determinants in the free pairing are
nonzero multiples of $|x-y|^2$. Differentiating the resulting
$|x-y|^{-6}$ on a half-axis gives $-768$ in that direction
and zero in the other three. The sign agrees with the negative
profile derivative in [Derivatives (8)](overlap_schedule_derivatives_dec26.md).
In the last summand of Local (2) this uses coefficient $-1/\rho_0$.
Smooth disjoint bumps retain rank eight. The norms in
[Original distances (5)](overlap_short_distance_dec25.md)
are handled by fixed rescaling of the bumps and their derivatives.
Remove the common $1/a_q^1$ when taking the free comparison.
Choose one fixed original level $q$ in the four-space functional.
[Matching (7)](overlap_current_comparison_matching_dec26.md)
is invertible on the scalar charge space and independent of the
profiles. Thus the eight transported tests stay fixed as the
period varies. Entrywise convergence along the selection following
[Limits (8)](overlap_schedule_limits_dec26.md) gives a uniform
inverse on its large-period tail after the cutoff limit. At finite
cutoff the onset can depend on the period. No interchange of limits
or uniformity in $q$ is needed.

## 4. Checks and scope

I used Git tree and blob reads and Python 3.13 with **-I -B -W error**.
In addition to the exact character, Clifford and derivative checks,
I tested the link identity at 32 roots on eight oriented antiperiodic
cycles with rational orthogonal transports. Direct exterior integration
of the centered polynomial on eight paired projections of dimension
eight verified 32,768 deletion cases. Five projections had zero vacuum
coefficient with 29 nonzero saturated words in total. Of the 14,336
charge-two cases, 480 had a nonzero full left side. On unrestricted
words the internal term was nonzero in 1,200 cases. Nine rational
noncommuting histories gave 63 ordered recursion checks and 45
failures on reversing the matrix order. The repository checks for
[Action](check_overlap_supercharge_action_dec25.py),
[Deletions](check_overlap_composite_contacts_dec25.py),
[Schedule](check_overlap_schedule_dec26.py) and
[Matching](check_overlap_current_comparison_dec26.py) passed.

The finite checks test algebra. The estimates above use the cited
analytic inputs. Acceptance covers the stated vector quotient and
bounded separated inverse. It does not determine the other channels,
a nested flux coefficient, a mass gap or a formal proof. No grade
decision is made.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.

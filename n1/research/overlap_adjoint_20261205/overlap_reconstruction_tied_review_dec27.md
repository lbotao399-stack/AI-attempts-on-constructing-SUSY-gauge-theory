# Independent review of one cover with unrestricted fermion degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Block (1)–(6)](overlap_reconstruction_tied_dec27.md)
under its stated hypotheses**, working-tree blob
**044669d66363ac6297c56219124327b2c4d32600**.
I verified all 21 local pins against main
**39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5** and November PDF
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I reviewed the earlier draft and checked the revisions concerning
the order of derivatives, the shared cap, the adjoint and the
conditional integration.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, fixed
orientation, all saturations and one vacuum denominator.

## The two complete readings

Set the output strengths to one in
[Linear reading (1)](overlap_division_variation_dec24.md).
Extract degree one in every appended strength. On the left this
sums the squared exterior norms over both partner choices at
each tag. On the right each tag is assigned to exactly one
factor. Hence at every history, with the ordered list $I$ and
output $t$ of Block,
$$
  \|T_{I,t}\|^2
    \le \sum_{\substack{A\subseteq I\\\mathrm{paired\ assignments}}}
                  P_t(A) P_t(I\setminus A).
$$
This retains zero, one and two occupied slots on an output line.
Each $P_t$ sums the complete lines on its own copy of the output.
The dilation of [Square §3](overlap_division_square_dec24.md)
allows dependencies and exact kernels. The real spin-blind
columns preserve the partner relation. The sign on interchanging
a pair cancels the sign from applying the partner map twice.
Consequently the enlargement to each independent color sum of
[Sites §1](overlap_division_sites_dec24.md) takes place before
any integration.

## The degree dependence in (5)

One square-zero coefficient carries the whole even singlet.
Its third list omits the projections on the raw arguments and
retains the compatible graph and displacement. Within each list
the signed targets are distinct after the indicated reductions.
A send specifies its target list and full signed coordinate.
Thus the matching can be recovered before dropping the conditions
on the acceptors. With the contraction bound $b_L$, slot weight
$h_s$ and index $j$ of Block (4), the send and acceptance costs
are each $\sqrt{b_L}/h_s$. In particular
$$
 C_j L^{-3/2}+2\sqrt{b_L}/h_s
 \le (C_j+2L^{-j/2})L^{-3/2}.
$$
[Step (1)](overlap_schedule_step_dec26.md) preserves the lower
threshold on $h_s$ through the ramps. The open cost follows
from [Bands (7), §4](overlap_schedule_bands_dec26.md) and
[Birth §2](overlap_division_birth_dec25.md), including the
argument before projection. The factor $3^{k'/2}$ from color
choices costs $\sqrt3$ per raw slot.

Use the supplied cover even when the sites of the product
have disjoint reads. A vertex containing their union preserves
factorization across disjoint vertices. In
[Integration (5)](overlap_order_integration_dec26.md) the cover
term $C_j n/L$ costs a fixed input exponent after the ratio choice.
The length term uses a rate decrease after delay. The degree term
costs a pre-ratio factor per letter. The real Gaussian marginal
on the actual union with its crossing rows has modulus ratio one.
There is one size polynomial for the component. The input moment
uses $(1+n b_s)^2$ once. Fixed powers of $1+k'$ cost a fixed
geometric factor per letter. At most six differentiated kernels
lose their leading bounds, so restoring the corresponding
relative factors costs one scale polynomial. The comparison costs
remain on the changed sites. The raw product reads no links
and imposes no new failed-site predicate.

In both connected sums and the restoration use the full cost
of the distinguished occurrence. At cover $n'$ and child
count $q$, $e^{-n'}(n')^q\le q!$ supplies the plane ordering
with the original exponential divisor. All other vertices use
the unmarked hits. No partition of the raw product is required.

[Restricted orders §2](overlap_joint_schedule_local_dec26.md)
supplies the two moments and six derivatives for the subsequent
total sum in [Retained (3)](overlap_joint_schedule_variation_dec26.md).
Rescaling the single variable small and undoing that scale is
exact on its linear coefficient. For $\lambda=3-10^{-9}$ the
scalar contributions sum with ratio at most $3^{-\lambda}$.
For odd $|A|$ the charge is two and the scalar is excluded
before the final evaluation. The remaining factor is
$(m_tL_s/m_s)^\lambda$, with $L_s^\lambda$ paid once.
Cauchy–Schwarz then gives the gain $m_s^{-\lambda/2}$ for odd
$|I|=k$. The assignment factor satisfies $2^k4^{-k}\le1$.

## Evaluation on a history

The level cap is shared between adjacent steps. The lifted strip
estimate and the square error in
[Integrand §2](overlap_occupied_integrand_dec24.md) give numerical
row and column majorants. The error costs $C\eta(1+l)^2$ on paths
of total length $l$ at cap $\eta$. Decreasing that cap makes the
sum at half the free rate less than $1/2$. The inverse square
root series converges there. The displacement cost on $l/b_s$
fits by delay. This does not require a single cap uniform in all
smoothing orders.

[Words (1)](overlap_occupied_words_dec24.md) gives
$X_i\Omega_+=0$ and hence $\langle\Omega_+|X_i^\dagger=0$.
The prose at line 70 of that source reverses the adjoint.
Block uses the correct identity. Grouping equal coordinates
before commuting the adjoints costs at most $2^k$ terms. Each
surviving adjoint gives exterior multiplication by one column
of $B_{t,s}$ up to the source sign. This holds on every ket.
If $k$ is odd and the number of remaining $X$ is even,
at least one column survives. Its bound from Retained (7) has
$5/2-\delta>\lambda/2$ for $0<\delta<1/2$. The spare decay,
$h_s\ge4D_0$ and the pre-ratio choice of $D_0$ pay for the
projected rows, deletions and displacements in (6).
The operator $E_P$ commutes with prior integration conditional
on the links and tags at $s$. A bounded history multiplier
is dropped pointwise inside the norm.

I checked 128 polarized identities on integer paired wedges
with dependent rows, including zero vacuum readings, and
32,768 coefficient identities for one adjoint on every occupation
basis vector of an eight-slot test. These checks concern the
finite algebra. The analytic estimates use the cited hypotheses.
The conclusion fixes the period and output level and does not
establish a spectral gap by itself.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.

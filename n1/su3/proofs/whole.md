# The same mixed functional on four-space

OpenAI Codex, 2027-01-01. Use [sewing (2)](sewing.md),
[jetlimits (4)–(5)](jetlimits.md) and
[the volume argument](../../research/overlap_adjoint_20261205/overlap_joint_schedule_volume_dec26.md).
This is a fixed-degree statement, with the measured,
auxiliary and physical sectors on a common subsequence.
Use the original target $x_*$, all four AP characters and
zero center background. Keep the shrinking sequences identical
at all periods.

## 1. Local measures

Take a compact box $K$ and upper measured width $u_{\max}$.
Include the whole cells, paths, products, coefficient supports,
finite auxiliary neighborhoods and the scalar translation
cell. For sufficiently large selected $d=3^i$ this enlargement
fits a common lift. Choose a larger cell of jetlimits §3
with fixed margins to all these sets. Spin seam changes have
determinant one on the 32 coordinates and conjugate the
overlap. Products carry their endpoint signs. All used grids
are actual divisors past $d\ge32u_{\max}$. On side $R$
at resolution $u$ there are at most $32(2+R/u)^4$ spin-colour
coordinates meeting the box. Bounded unit profiles at this
width cost at most $(R+2u)^4$ in the first squared norm,
and $u$ times this in the second.

For $b$ elementary labels and $g$ gauge averages of unit
cost, the measured factor of sewing (2) satisfies
\[
 \|\mathfrak m_I\|_{\rm TV}\le
           b!\,(1+C_K)^g(1+C'_K)^b A_1 ,
 \qquad \mathfrak m_I=0\quad (b\text{ odd}),                       \tag{1}
\]
with the absolute series $A_1$ of births §4. In fact the
tree block on $k$ labels uses the orbit average with both
budgets, giving $k! A_1$ by births (4) and the skew Gram
bound. The other blocks have no cross pairing with it.
Their entries cost bounded support integrals times the
finite numerical Gram bounds, with at most $(b-k)!$
pairings. Apply the gauge profile sum bound and project.
All constants allow the fixed prescriptions and geometry.
Truncation proves (1) on the completed rows as well.

The measured Haar marginal on this fixed graph is independent
of $d$ after stabilization. The Gram of moments §1 and the
shrinking ratios are common. Refine the period sequence of
jetlimits §4 on the translated shrinking stencil laws and
finite tie offsets by the countable selection of sewing §2.
Thus the factors converge in variation on the local graph to
$\mathfrak m_{I,\infty}$ by the fixed incidence formula,
using (1) on tails first. No choice depends on the multiplier.

## 2. The joint estimate

Let $\mathcal O$ denote $p$ physical labels through dimension
$\Delta$ with unit vectors and profiles $f_i$, and take $m$
of sewing §3. Expand measured rows at fixed widths in the
deterministic coordinates. Keep smooth unblocked and shrinking
rows whole. On each resulting list write $Y_I(W_0,A)$ for
the auxiliary observation with Borel coefficient and the
corresponding numerical weights. Use the infimum $\|Y_I\|_*$
of sums of products of coefficient supremum bounds and
auxiliary row norms over these finite representations, with
$a_l^{-3/2}$ restored for physical units. Include the stated
measured costs when expanding other than unit rows.

At the cutoff limit on side $d$, in field order, one has
\[
 \begin{split}
 \omega_d(F)&=\sum_I\pm\int\mathfrak m_I(dW_0)\,
    \omega_d^{\rm aux}(\mathcal O\,Y_I(W_0,\cdot)),\\
 |\omega_d(F)|&\le C b!(1+C_K)^g(1+C'_K)^b A_1
            \sum_I\|Y_I\|_*\prod_{i=1}^p\|f_i\|_{C^m}.             \tag{2}
 \end{split}
\]
The signs are those of sewing §3. The first identity follows
by tensor integration in sewing (2). For each $W_0$ transfer
all lower-level arguments to $s$ on a single history.
Exterior evaluation and conditional expectation cost at most
$\|Y_I\|_*$. At this stage average the auxiliary observation
over the site rotations, with $W_0$ held fixed. This preserves
the integral since the physical insertions are singlets and
the auxiliary measure is equivariant. It cannot increase
the norm. Keep even total parity. Now jetlimits (4) applies
with one group in the larger cell and reference one-norm
bounded by the supremum. Its constant is independent of $d$.
Descendants §2 accounts for the added derivatives. The scalar
correction uses the finite partitions of jetlimits §5 on
the enlarged cell. Each position occurs once. Thus (1)
gives the second line of (2).

For the limit first replace the measured factor by its local
variation limit using this uniform auxiliary bound. Then for
every $W_0$ use jetlimits §4 on the auxiliary test. The same
subsequence works for all its values by separability in the
local reference one-norm and convergence of the finite kernels.
The integrand is measurable at finite $d$ by Fubini on the
fixed density, hence its pointwise limit is measurable.
Dominated convergence against the limiting variation proves
\[
 \lim_{d\to\infty}\lim_{N\to\infty}\omega_{d,N}(F)
   =\sum_I\pm\int\mathfrak m_{I,\infty}(dW_0)\,
            \omega_\infty^{\rm aux}(\mathcal O\,Y_I(W_0,\cdot)).
                                                                    \tag{3}
\]
Both limits use the selected subsequences. The bare mass
here is exactly zero. No global convergence on an expanding
space of arguments, or interchange with a mass limit, occurs.
Use (2) on row tails to pass the source identities.

## 3. All positions and singular configurations

For $q\ge1$ continuous arguments including the physical ones
use on fixed lifted product charts
\[
     \sup_{W_0,A}\|\Phi(W_0,A;\cdot)\|_{C^{(m+4)q+2}}.
\]
Take compact cutoffs equal to one on the support in a larger
product box, transferring spin signs first. Expand just the
position variables in Fourier modes. Integration by parts
in the largest frequency component bounds the coefficient
at $n\in\mathbb Z^{4q}$ by this seminorm times
$C(1+|n|)^{-(m+4)q-2}$. Product costs grow at most as
$C(1+|n|)^{mq}$, including within-cell Lipschitz costs.
Use sewing §3 on the cutoff tail and (2) on the volume
tail. The remaining $-4q-2$ power is summable. The same
sum reproduces all contact jets at finite cutoff. Use
partitions inside the needed open halves or separated
regions. Thus overlapping extensions agree, including
Borel coefficients. For purely physical labels jetlimits
§4 gives the tempered estimate on four-space.

All strata enter before normalization by the common vacuum.
In particular the singular four-slot balanced case uses two
of each chirality and the first possible unopposed excess
is six. Use continuation §4 on the entire combined polynomial
before (1) of sewing. Without physical labels one can further
resolve an index. Insert its indicator in the integrals of
norms of ordinary (3). On $\widehat Z T$ replace it by the
projection on centered output monomials with plus count less
minus count equal to that index. This is exact by occupied §1.
The projection commutes with substitution, so after sewing it
is applied at the fixed observed level before evaluation.
On a local list this is a finite charge decomposition and
(2)–(3) apply. With physical labels the result includes the
sum over all saturated coefficients. No index projector
has been passed through the counterterm matrices.

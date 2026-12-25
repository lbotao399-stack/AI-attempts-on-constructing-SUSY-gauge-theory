# Compactness in variation of the entire observed density at fixed physical resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [raw (1)–(3)](overlap_mixed_raw_dec25.md)
through **0bb593d6a1ac933960ee1fe6120deee3d4d60371**,
[witness (1)–(3)](overlap_spectrum_witness_dec25.md),
blob **61ee13bc568520a84892bd829d403877153cc183**,
and [November §7.1, pp. 36–38, (118.15)–(118.17), pp. 953–954](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Keep the real zero-mass history of [probe §1](overlap_spectrum_probe_dec25.md).
Here a fixed resolution $j$ has finite spacing
$a_j=(n_0 L^j)^{-1}$ and $V_j=(n_0 d L^j)^4$ sites.
We stop above **all** the desired resolutions.

## 1. Uniform bounds before choosing the output functional

Use ordered lists of the 24 physical current and
six bilinear orientations with arbitrary smooth profiles
on a fixed box $B$. Include the inverse matrices,
the degree-two terms and all the prescriptions of
[birth §1](overlap_division_birth_dec25.md). No
elementary tags are needed yet. Let $\mathcal H_{j,u}$
be the resulting coefficient ket density at level $j$
for a birth at $u>j$, divided by the original
$\mathcal Z$. It is relative to Haar on the links
and the reference repair law there. All other variables
above $j$ have been integrated. Include **all** scalar
subtractions for this birth, also the pending ones
in witness (2). We suppress $N$ in the subscript.
For $u=N$ use the actual bare marks of the same fit.

Use $L^\infty$ in these link and tag variables and
the exterior Hilbert norm on the ket. Sum coefficient
norms at the physical radii of [scalar §3](overlap_division_scalar_dec24.md)
with unit $C^4$ profiles and unit orientation bounds.
At each fixed $j$ we have
$$
 \begin{aligned}
   \|\mathcal H_{j,u}\|&\le
      \exp\{C_B r^2+[C(1+x_j)+w_0 L^{-4j}+C(r+r^2)]V_j\},\\
   \|\mathcal H_{j,t}-\mathcal H_{j,N}\|
          &\le C_{d,j,B}\,L^{-(t-1-j)/20},
                  \qquad j<t<N .                                  \tag{1}
 \end{aligned}
$$
Here a fixed factor in the first bound can be
absorbed in $C$. The comparison constant can be
taken as the first exponential with increased
constants. At the other fixed periods use their
own $w_0$ as in [target (2)](overlap_division_target_dec24.md).

These inequalities hold also with the coefficient sum
**outside** the essential supremum. To verify this
strengthening of the scalar evaluation, use
[collision (11)](overlap_division_collision_dec24.md)
and the two scalar sums in witness (2) before choosing
the last functional. The first scalar sum costs at
most $C_B r^2$. The second costs at most
$C(r+r^2)\sum_{l<j\ {\rm levels}} V_l$.
For each regular entry take its derivative-order-zero
majorant on its good support. For each packing
coefficient use the absolute branch sums including
the assigned flags. On an actual array its indicator
is bounded by one. The sum over disjoint supports
is bounded by the full exponential of the individual
costs. The products of the weighted slot norms
dominate the operator norms of the corresponding
strings. Thus multiplication by all marked
increments costs at most $\exp(C r V_j)$ by the
per-anchor estimates. For the remaining ket and
the unmarked scalar use [first boxes §1](overlap_division_small_dec24.md)
and [target (3)–(4)](overlap_division_target_dec24.md).
These estimates use sums of individual majorants
before evaluating on links. In particular no
cancellation in an integral of a last bra enters.

For the difference use [matching (3),(7),(9)](overlap_division_matching_dec25.md)
at $j$ and its (10)–(11) for the two scalar sums,
as in witness §1. In a product with one distinguished
difference, the remaining absolute sum has the
preceding exponential bound. The sum at the
distinguished factor costs at most
$C_B(1+V_j)L^{-(t-1-j)/20}$. For the pending terms
the sum uses
$\sum_{l<j\ {\rm levels}} V_l L^{-(t-2-l)/20}
 \le V_j L^{-(t-1-j)/20}/(L^4-1)$.
This proves (1) after increasing constants.
At a fixed ordered degree $b>0$, multiplying the
first bound by
$$
                  (8b/r)^b\prod_{\ell=1}^b\|f_\ell\|_{C^4}         \tag{2}
$$
suffices for the coefficient. The empty coefficient
uses factor one. These bounds do not require any
separation or even parity of the marked list.
An odd marked coefficient can be tested against an
odd observation of the output.

## 2. One further integration

Fix $s\ge0$ and take $j=s+1<t$. At fixed $s,d$ the
source-free transfer of the *entire* ket from $j$
to $s$ is a compact integral operator on the
corresponding $L^2$ spaces. The spaces include
the coefficient Hilbert space of that lattice.
For its application here we show also convergence
of the operators in norm along a subsequence.

The reference probability measures for the two
arrays are fixed at these resolutions. Include
Haar frames and the instruction laws of
[repair §1](overlap_occupied_repair_dec24.md).
Take all intermediate predictor and tree tags
with their fixed reference probabilities and sum
or integrate them at the step. Denote by $V,U$
the actual links at $j,s$, respectively. At fixed
choices the link kernel from §7.1 has density
$$
  Z_{\beta_j\kappa}^{-4V_s}
    \exp\left\{-\beta_j\kappa
        \sum_{\substack{b\\\mathrm{positive\ output\ bonds}}}
                   s(U_b Q_b(V)^{-1})\right\},\qquad
    Z_{\beta_j\kappa}=\int e^{-\beta_j\kappa s(g)}\,dg .            \tag{3}
$$
In (3) $s(g)=1-\operatorname{Tr}g/2$, $dg$ is
probability Haar and $\kappa$ is the block noise
stiffness. Every occurrence of a site or bond uses
the same outcome. Multiply by all exact choice
likelihoods, including zero for excluded choices.
A likelihood on $k$ alternatives relative to uniform
probability is at most $k$. At a fixed pair of
resolutions there are finitely many such factors
and their product is bounded independently of $N$.
By $0\le s(g)\le2$ and the real fitted bounds,
(3) is bounded by $\exp(8\beta_j\kappa V_s)$,
with $\sup_{N>j}\beta_j<\infty$ at fixed $j,d$.

The remaining kernel is precisely the exterior
substitution of $e^{z_s/2} S_s$ in the centered
coordinates, of norm at most one by
[variation §3](overlap_division_variation_dec24.md).
In particular the entire kernel **before**
the intermediate tag integration is bounded
on this product of probability spaces. Use the
raw-tree choice of [integrand §1](overlap_occupied_integrand_dec24.md).
The actual predictor, probability branches, fixed
clipping, fourfold box and repair maps are fixed
measurable functions of these data. Only the
fitted $\beta_j,z_s$ vary in this operation.
The running projections, sector decompositions
and reference graphs are used to *estimate*
$\mathcal H_{j,u}$. They are absent in the
direct substitution on this ket. Both the
input and output use the fixed canonical basis
of [words §1](overlap_occupied_words_dec24.md).
No symmetry of a discontinuity set is needed.

Select a common subsequence on which $\beta_j,z_s$
converge at every fixed $s,d$, possible by their
bounds and a countable diagonal. Formula (3) and
every entry of the exterior substitution then
converge by ordinary continuity in these two
parameters. Dominated convergence gives convergence
in $L^2$ of the matrix kernels, also after the
intermediate tags are integrated. The matrices
are finite at fixed resolutions. For completeness,
approximate each entry of the limiting kernel by
finite sums of products of simple functions in the
two variables. Rectangles generate the product
sigma algebra, so these sums are dense in $L^2$.
The resulting operators have finite rank and
the operator norm error is bounded by the kernel
$L^2$ error, summed in squares over entries, by
Cauchy–Schwarz. This proves compactness and the
asserted norm convergence.

## 3. A common limit on whole physical histories

Apply the preceding operators to $\mathcal H_{s+1,N}$
at a fixed ordered coefficient. Their outputs are
exactly $\mathcal H_{s,N}$. Indeed no new physical
mark is made at that step. The scalar corrections
have already been included as numerical factors.
Full transfer is linear, with the same probability
law and vacuum at all steps. By (1)–(2) the input
is bounded in $L^2$. Replacing the operator by
its limit costs a vanishing norm on this ball.
Compactness gives a strongly convergent subsequence
at $s$. The second line of (1) gives the **same**
limit with birth $t=t(N)$.

Select for every integer $s,i$, every word and
all products of profiles from a countable dense
$C^4$ set, with spin lifts as in
[limits §4](overlap_spectrum_limits_dec25.md).
Telescope one profile at a time in (2) to recover
strong convergence for all fixed smooth profiles.
In particular we have $L^1$ convergence of the
full ket density at $s$, before any contraction
of its spin, color, site or exterior coordinates.
The argument is within the subsequence of
[witness §3](overlap_spectrum_witness_dec25.md)
so includes its fixed positive margin.

Now retain all links and tags from $s$ through
zero, including the intervening choice variables.
Multiply the level-$s$ density by the actual
conditional likelihoods for the remaining draws
but **do not** act on its slots yet. The result
converges in $L^1$ for the full fixed history.
For the difference in the level-$s$ density use
normalization of the laws below $s$. For the
difference of those laws use dominated convergence
in their finite product of (3) and bounded
likelihoods, against the fixed limiting integrable
density. In particular this convergence is in
variation for the integrals against arbitrary
bounded Borel functions of these simultaneous
observations. It is independent of any countability
assumption on those functions. Later substitutions
$B_{l,s}$ for $l\le s$ converge entrywise at fixed
history and are uniformly bounded in operator norm.
Thus one can also read them in these integrals.
The estimate is at fixed $s,d$. The dependence
in (1) grows with both.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

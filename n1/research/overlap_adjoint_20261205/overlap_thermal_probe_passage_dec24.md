# One unpaired interval with the full low matrix in the integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the target (1)](overlap_thermal_probe_target_dec24.md)
and [the slab comparison (1)](overlap_thermal_probe_strip_dec24.md)
at **604093ef6182835e62a4435ff095af81bc7562e5**.

Take a specified interval of $L=\lceil\beta\ell^2\rceil$
axial bonds on a specified transverse line. Consider two
columns $v,w$ of norm at most one, each made of one path per
nonzero site acting on deterministic spin and color data.
Products and their inverses may be used. Assume that in the
slab of those axial coordinates

* every path of $v$ uses that entire interval once in one
  direction without any other visit to its bonds, and no
  path of $w$ uses them,
* each path uses axial bonds on at most $q$ transverse lines
  there, with $q\ge1$. Different sites can use different lines.

For $T=t(A-\mathrm i t)^{-1}$ as in the slab estimate,
$e^{-B\beta}\le t\le\beta^{-1}$, let $Y$ stand for
$1,\operatorname{Re}T,\operatorname{Im}T$ or $T$.
Then in the original measure at $0\le m\le1$,
$$
 \boxed{\displaystyle
      \left|\mathbb E_m\langle v,Yw\rangle\right|
           \le C_B(1+q)\ell^{20}\beta^{-1/16}.}                     \tag{1}
$$
One can also multiply the integrand by a scalar of modulus at
most one that depends on the fixed exterior of §1 below.
The absolute value is **after** integration. The conclusion
permits arbitrarily many different lines across the column.
The proof is linear in the covariance and retains singular
fields at every mass. No independent vacuum is substituted.

## 1. A joint experiment at the original mass

Use one Hermitian choice of $Y$ at a time, with $\|Y\|\le1$.
Conditional on all the links draw a centered circular complex
Gaussian column $z$ with
$$
                   \mathbb E(zz^\dagger\mid U)=2\,1+Y(U).
$$
Thus the normalization is the conditional Gaussian probability
at **each** field. For $Y=1$ the experiment is constant in $U$.
Use the transverse parity containing the specified line. Denote
the $N^3/2$ free line intervals of this parity by $X$ and
the other links by $W$. Given $W$ the pure gauge conditional
$\mu_W$ is a product over the free lines and their individual
bonds. A face meets at most one free bond. Let $\mathbb P$
denote the joint law of $W,X,z$.

With $D_{\rm KL}$ the relative entropy against its second
probability, conditional divergences being averaged in their
first law, we claim
$$
            D_{\rm KL}\big(\mathbb P\,\Vert\,
                         \mathbb P_{W,z}\,\mu_W\big)
                       \le C_B N^3\ell^{40}\beta^{-1/8}.            \tag{2}
$$
In fact the chain rule gives the free gauge conditional
divergence given $W$ plus $I(X:z\mid W)$, the conditional
relative entropy to the product of their conditional marginals.
The first term is at most $C N^3\ell^{40}\beta^{-1/8}$ by
[moving gauge (1)](overlap_thermal_rows_gauge_dec23.md),
blob **2decb415dbfb49fcade8038dcfcde7b4dcac35b5**, with $L+1$
in place of $L$. This length change obeys the same separation,
level count and initial bound $(L+1)\ell^{33}\beta^{-3/2}$ in
the [interleaving (5)–(6)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**.
Condition additionally on the other links of the slab and
drop their marginal divergence as in
[rotation §1](overlap_tree_window_rotation_dec24.md).

At fixed $W$ draw $X'$ independently with the actual
conditional law of $X$. Convexity in the reference law bounds
the information by the expected divergence between the two
Gaussian probabilities at $U=(W,X)$ and $U'=(W,X')$.
For their covariances $G,G'$ the divergence is
$$
 \operatorname{Tr}(K-1-\log K),\qquad K=(G')^{-1/2}G(G')^{-1/2}.
$$
This follows by integrating the log ratio of densities
$e^{-z^\dagger G^{-1}z}/(\pi^{12V}\det G)$.
The spectrum of $K$ lies in $[1/3,3]$ since $1\le G,G'\le3$.
The scalar Taylor bound gives $C\|G-G'\|_{\rm HS}^2$.
The two fields have the required marginals in slab (1),
so the expected cost is at most $C_B N^3\ell\beta^{-2/5}$.
This proves (2). In particular, conditioning the gauge field
on the extra column has been charged.

## 2. Revealing one line in random order

Let $i$ be the specified free line. Give the free lines
independent uniform priorities in $[0,1]$, independent of
the joint experiment. For a parameter $u\in[0,1]$, retain a
random subset $J$ of the lines other than $i$, each included
independently with probability $u$. Put
$$
 h_i(u)=\mathbb E_J D_{\rm KL}
      \big(\mathbb P(X_i\mid W,z,X_J)\,\Vert\,\mu_{W,i}\big)
$$
where $\mu_{W,i}$ is the corresponding pure factor. Given
priority $u$ of $i$, the earlier lines have exactly this subset
law. The chain rule in increasing priority order and (2) give
$$
             \int_0^1 h_i(u)\,du\le C_B\ell^{40}\beta^{-1/8}.         \tag{3}
$$
Indeed summing the integrals over all $i$ gives the left side
of (2). The integrals agree by transverse translations
preserving the parity, with the seam restored on spinors.
The gauge law is invariant and the covariance of $z$ is
unitarily conjugated by the signed translation. This argument
does not expose the test paths in the conditioning data.

Evaluate
$$
          F(U,z)=\langle v,z\rangle\langle z,w\rangle
                                    -2\langle v,w\rangle .
$$
Include the optional exterior multiplier in $F$ throughout.
In the first experiment keep the actual marginal on
$W,z,X_J,X_i$ and fill the other lines independently from
$\mu_W$. In the second keep the marginal on $W,z,X_J$
and fill all the others including $i$ from $\mu_W$.
Call the difference of the two expectations, averaged in $J$,
$P(u)$. For fixed $J$ the joint divergence is exactly the
conditional divergence in $h_i(u)$. Both integrals of $|F|^2$
are bounded by an absolute constant. To see this, sample the
whole original field, then its Gaussian, then perform the
assigned independent replacements without using the Gaussian.
Given the original and replacement fields both tested
projections of the Gaussian have variance at most three.
The fourth moments are at most eighteen. This also verifies
integrability without a bound on the full length of $z$.

For probability densities $p,p'$ on a common reference,
Cauchy–Schwarz on $(\sqrt p-\sqrt{p'})(\sqrt p+\sqrt{p'})$
bounds the squared expectation difference by
$$
 2\left(\int |F|^2(p+p')\right)\int(\sqrt p-\sqrt{p'})^2 .
$$
The last integral is at most the divergence, by
$-2\log x\ge2(1-x)$ at $x=\sqrt{p'/p}$ integrated against $p$.
Thus $|P(u)|^2\le C h_i(u)$ by Jensen.

## 3. Returning every line to the actual law

$P(u)$ is a polynomial of degree at most $2q$.
Indeed perform the two completions from the same original
sample and a separate list of independent pure bonds at $W$.
Expand $F$ by its two site arguments, also expanding the
subtracted identity term. At a given pair, only the inclusion
indicators on those two paths can affect the result. Averaging
over at most $2q$ Bernoulli choices gives the degree bound.
All sums are finite. No bound on the sum of moduli of the
site expansion is needed.

For the Legendre polynomials $P_j$ with $P_j(1)=1$, the functions
$\sqrt{2j+1}P_j(2u-1)$ are orthonormal on $[0,1]$. Expanding a
polynomial of degree $2q$ and using Cauchy–Schwarz at one gives
$$
      |P(1)|^2\le
          \left(\sum_{\substack{0\le j\le2q\\{\rm degrees}}}(2j+1)\right)
                       \int_0^1|P(u)|^2du
                 \le C_B(2q+1)^2\ell^{40}\beta^{-1/8}.               \tag{4}
$$
At $u=1$ the first expectation is the required original
reading, by conditioning on $U$. In the second only the line
$i$ is replaced. At fixed original and resampled links,
integration over $z$ leaves $Y(U)$ at the **original** field
and the columns on the changed field.

Use the good staple test of [transverse §2](overlap_thermal_rows_transverse_dec23.md),
blob **53fea317e17f13c2a67a9b011fba90155c7e215f**.
With at least $L/2$ good bonds the conditional adjoint mean
on the whole line has norm at most $(1-c/\beta)^{L/2}$,
by independence and the bound on each factor. The same holds
for its transpose. Each nonzero site of $v$ contains the
specified consecutive passage, with all remaining transports
fixed in the second expectation. Its resulting mean column
has norm at most $e^{-cL/(2\beta)}$. The other column and the
matrix are fixed. In the exceptional case bound by one. Its
probability is at most $C/\beta$ by Markov on the number of
failures, since failure requires an incident face with fixed
positive deficit and the expected deficit on each face is
$O(1/\beta)$ by [translated tails (2)–(3)](overlap_path_law_dec20.md),
blob **698dcb137b2e6f448a3fdbe443518aade689e764**, at length one.
These events depend only on $W$. This bounds the second
expectation by $e^{-cL/(2\beta)}+C/\beta$. Equation (4) gives
(1), with two Hermitian terms for $T$.

For descending paths one may take $q\le C\ell$. Within any
axial interval of length $L$, the places smaller than $L$
provide at most $1+\log_3 L$ runs in that axis. For larger
places, each nonempty run has length at least $L$ and they
have disjoint consecutive axial spans. At most two can meet
the interval in bonds on a common lift. A wrap at the interval
origin costs at most two such lists. This counts lines for
each path separately even if the output cell is macroscopic.

For example at $0<m<1$ take $t=m/\sqrt{1-m^2}$ in the
permitted height range. The exact ordinary multiplier satisfies
$$
       m D_m^{-1}=B_t+
                  \sqrt{\frac{1-m}{1+m}}(\operatorname{Re}T)\Gamma.
                                                                        \tag{5}
$$
Multiply out using $D_m^\dagger=m+(1-m)A\Gamma$ and
$D_m^\dagger D_m=m^2+(1-m^2)A^2$. The constant spin matrix
can be put on $w$ before the transports. Thus (1) also bounds
the actual mass-weighted ordinary entry. At $m=0$ equation
(5) is not used. The unchanged matrix in the resampled
experiment above is part of the comparison, with the cost
of its dependence on the changed bonds paid in (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

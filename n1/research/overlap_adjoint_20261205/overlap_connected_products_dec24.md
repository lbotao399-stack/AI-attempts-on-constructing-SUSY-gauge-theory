# Exterior products of conditional Gaussian mixtures

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap C14.2, C17 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [columns (1)](overlap_connected_rows_dec24.md) at
**e1000325979543398f593d9daec75b33315c4411**,
[chain (1)–(3)](overlap_joint_kernel_dec24.md) and
[joint series (2)–(5)](overlap_joint_series_dec24.md).
Use their tags, restricting tree rows to the original nested
partitions, with total exterior radii at most $R$ in each list.
The linear clover tags have the stated unit $C^1$ profiles on a
fixed physical box. Their site power in the column is $a^2$.

For the moment take any $0<m\le1$. Let $H_\theta$ be the
normalized exponential at the fine links with the fine ordinary
block multiplied by $\theta\in[0,1]$. Thus $H_1=H$ is the
original test and $H_0$ keeps the mixed and noise blocks.
The mass in the sea is fixed throughout. Use the coefficient
measures on unordered lists of singular values of $|D|$, with
multiplication by union including multiplicities, as in joint
series §1. The empty list is the unit. One may also include
the birth number in a noise pair. A complex multiplier of
modulus at most one on an individual skew summand is allowed,
common to all occurrences of that summand in the matrix.
Use $\|\cdot\|_{r,\mathrm{var}}$ of that proof, with radii
$r=(r_i)$, and $[\,\cdot\,]_{2d}$ for the term of degree $2d$.

For any finite decreasing filtration $\mathcal F_k$ of the fine
gauge probability, put
$$
 H^{(k)}_\theta=\mathbb E_m(H_\theta\mid\mathcal F_k),\qquad
                          T=1+a/m.
$$
We use regular conditional distributions, in particular those
of the actual retained gauge products, and a terminal trivial
sigma-algebra if desired. For $p\ge2$ fixed and $d\ge1$ define
$$
 B_d=\max_k\sum_{\substack{1\le q\le d\\\mathrm{powers}}}
 \big\|[(H_\theta^{(k)}-1)^q]_{2d}\big\|_{r,\mathrm{var}} .
$$
The estimate is uniform in $\theta$ and in the number of
tags and levels. With $C_{p,R}$ allowed to change between bounds,
$$
 \boxed{\displaystyle
 \|B_d\|_{L^p}\le
 \left(\frac{C_{p,R}T(1+\log d)}d\right)^d+
 C_p e^{-c_p\beta}
 \left(\frac{C_{p,R}T(1+\log d+\beta d^{-1/4})}d\right)^d .}         \tag{1}
$$
The second term is absent if there are no linear clover tags.
For $\theta=0$ use $T=1$ in both terms. The filtration bound
is in the vacuum probability. No supremum over fine fields is
being taken in this statement.

## 1. Keep the product before extracting the degree

At one conditioning value take $q$ independent fields $U_j$
from its conditional probability. Use $K_j$ for their respective
quadratic exponents, including their own spectral marks. For a
fixed set of $2d$ tags the coefficient in question is the integral
of the sum of the coefficients of
$$
       \exp\left(\sum_{\substack{1\le j\le q\\\mathrm{copies}}}
                              z_j K_j\right)
$$
at the auxiliary monomials $z_1^{n_1}\cdots z_q^{n_q}$ with
all $n_j\ge1$ and total $d$. Indeed the even exponents commute,
and every factor must contribute positive degree. The auxiliary
fields implement products of conditional integrals only.

For one such monomial take circles $|z_j|=n_j/d$. Cauchy's
formula costs at most
$$
        \prod_{\substack{1\le j\le q\\\mathrm{copies}}}
                       (d/n_j)^{n_j}\le d^d .
$$
At fixed fields on these circles use the skew-pair decomposition
of joint series §3 in the direct sum over $j$, multiplying each
copy's rows by a square root of $z_j$. Include a square root
of any extra pair multiplier on its two slots. The signs of the
original skew pairs are unchanged. If the concatenated rows on
the selected tags have lengths $L_i$, the variation of this
coefficient is at most
$$
                         e^d\prod_{\substack{i\\\mathrm{tags}}}L_i .
                                                                    \tag{2}
$$
In detail, divide each row by its length. Zero rows give zero.
The sum of squared column norms is $2d$. A nonzero term selects
$d$ distinct skew pairs and its determinant costs the product
of the selected column norms. Bound the product for each pair
by half the squared norms added together. The sum over subsets
costs at most $d^d/d!\le e^d$. Grouping by mark lists can only
reduce variation. This calculation also permits expansion by
linearity in the concatenated rows. It would in general be lost
by bounding every partition of the $2d$ tags separately.

In (2) one may take
$$
 L_i^2=
   \sum_{\substack{1\le j\le q\\\mathrm{copies}}}\frac{n_j}d
   \left[T\|v_i(U_j)\|^2+
          \sum_{\substack{l\\\mathrm{births}}}\|u_{i,l}(U_j)\|^2\right].
$$
The birth sum is bounded by $(\sqrt3-1)^{-2}$. A ray or a polar
column has bounded norm deterministically. For a tree column,
by conditional Jensen at exponent $d$,
$$
 \left(\mathbb E[L_i^{2d}\mid\mathcal F_k]\right)^{1/(2d)}
   \le C\sqrt T
       \left(1+
           \mathbb E_m[\|v_i\|^{2d}\mid\mathcal F_k]^{1/(2d)}
       \right).
$$
Here and below the expectation on the left integrates the
conditional copies. With $4d$ in place of $2d$ the same proof
works. In either case, take the maximum over $k$ on the
right, in $L^{4dp}$ of the original law. By reverse Doob at
exponent respectively $2p$ or $p$, and columns (1) at $4dp$,
the cost is at most
$$
                         C_p\sqrt{T(1+\log d)} .                   \tag{3}
$$
In particular the bound does not assume conditional gauge
symmetry at a prescribed value of the retained links.

## 2. Large clovers in the same determinant

On the event of [clover projection (1)–(2)](overlap_clover_projection_dec23.md),
blob **bd63fd3dc1138e20718add8a0e7def448cfa7844**,
the linear clover columns have bounded norm as well. Use the
common event for the linear clovers alone, with complement
$\mathcal B$ of probability $\le Ca^{1/3}\beta^3\le C e^{-c\beta}$.
If any conditional copy is exceptional, its conditional union
probability is bounded by $q\mathbb P_m(\mathcal B\mid\mathcal F_k)$.
In the integral of (2), use Hölder at $4d$ on each row and two
on this event. Its additional maximal factor in $L^{2p}$ costs
$$
     \sqrt q\,
      \left\|\max_k\mathbb P_m(\mathcal B\mid\mathcal F_k)
                            \right\|_{L^p}^{1/2}
              \le C_p\sqrt d\, e^{-c_p\beta}.                      \tag{4}
$$
For the rows use $L^{4dp}$ as in (3), since $2d/(4dp)=1/(2p)$.

The everywhere bound for each linear clover column in (2)
would cost $C\sqrt{T\beta}$. Improve it **on the exceptional
part** as follows. Partition the physical support box into
at most $C\sqrt d$ cubes of diameter at most $C d^{-1/8}$,
using $\lceil d^{1/8}\rceil$ divisions per axis. On each cube
freeze the spin profile at a point of it. By the unit first
derivatives the difference row costs
$C\sqrt{T\beta}\,d^{-1/8}$ on the whole direct sum, since
$a^4$ times the number of sites in the box is bounded,
$|F_p/g|\le C\sqrt\beta$ and the linear clover is a fine
spectator without noise. The frozen rows have joint rank at
most $C'\sqrt d$. Indeed the same piecewise constant spin data
go into **every copy** by one linear map, with only the two
types of source, six planes and four spin entries per cube.
This counts no independent profile for each copy. It also
covers mesh sizes smaller than a lattice spacing.

Expand (2) in the frozen and difference rows before using
the column bound there. Every determinant with more than
$C'\sqrt d$ frozen rows vanishes. Thus one may charge
$C\sqrt{T\beta}\,d^{-1/8}$ on every linear clover row at
a total extra cost bounded by
$$
                  2^{2d} d^{C'\sqrt d/8}\le C''{}^d .              \tag{5}
$$
No rank estimate on the spectral projection itself is used.

## 3. Absolute sum

On the good part use the bounded clovers and (3). On the
exceptional part apply (3)–(5). This gives, for the coefficient
on the $2d$ tags, including the Cauchy cost,
$$
 (C_p T d)^d\left[(1+\log d)^d+
            e^{-c_p\beta}(1+\log d+\beta d^{-1/4})^d\right].
$$
The number of positive compositions summed over all $q$ is
$2^{d-1}$ and is absorbed into $C_p^d$, as is $\sqrt d$.
Sum over the sets of tags with products of radii. Their
weights sum to at most $(2R)^{2d}/(2d)!$.
Using $(2d)!\ge (2d/e)^{2d}$ proves (1).
This proof bounds the sum of the scalar $L^p$ costs of
the maxima as well. The estimates pass to countable
lists by finite exhaustion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

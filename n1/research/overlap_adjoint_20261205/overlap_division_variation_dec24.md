# Full variation before the gauge integrations at any fixed auxiliary resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17, C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the square identity](overlap_division_square_dec24.md)
through **58325314016722b6c7a5adbcd4cfee99b3f9cca4** and
the [vacuum selection (2)–(4)](overlap_division_target_dec24.md).
The first bound is exact at a single original field.
The second applies in the microscopic vacuum units after the
selection, including tests of the entire finer history.

## 1. Linear evaluation of the Hilbert norm

Keep the list of chiral rows and partners of square §1. For
$0\le s_j<\infty$ let $v$ be the ket whose centered
coefficients are all the microscopic centered coefficients
on the rows $\sqrt{s_j}\,f_{j,\epsilon}$, with the full
two choices per label available in the exterior algebra.
Equivalently this specifies its image in the coefficient
Hilbert space under [words §1](overlap_occupied_words_dec24.md).
For an arbitrary subset $E$ of the individual slots $(j,\epsilon)$,
let $T(E)$ be the unscaled matrix element on just those rows
in paired order. Include the empty subset and allow both
coordinates of the same pair. Then
$$
 \boxed{\displaystyle
   \|v\|^2
   =\sum_{\substack{E\subset I\times\{0,1\}\\\mathrm{slot\ sets}}}
        |T(E)|^2\prod_{\substack{(j,\epsilon)\in E\\\mathrm{slots}}}s_j
   =\left(\sum_{\substack{A\subseteq I\\\mathrm{line\ sets}}}
        P(A)\prod_{\substack{j\in A\\\mathrm{labels}}}s_j\right)^2 .}  \tag{1}
$$
For orthonormal paired rows, take the **entire**
polynomial in square (2). For a doubly changed line there
is a unique complex row selection, as for an unchanged one.
For a singly changed line the two choices give exactly
the corresponding minors, including their absolute
values. This accounts for every term in the first sum.
For general rows use the dilation of square §3. Compensate
the extra power $\alpha$ per individual slot by replacing
$s_j$ by $s_j/\alpha^2$ throughout. This proves (1) at
every rank, including exact kernels.

Let $\xi$ have coefficient one on the empty word, coefficient
$\prod_{j\in A\ {\rm labels}}\sigma_j$ on the complete lines $A$
in paired order, and zero on all other words. The second sum
in (1) is nonnegative. Hence
$$
        \|v\|=\langle\xi,v\rangle,\qquad
                       \|\xi\|=2^{|I|/2}.                          \tag{2}
$$
This is a common **linear** reading of the norm on all
these vectors. If the rows, their strengths and the original
gauge field are random, for fixed output types and
any finite positive integration law $\mu$ we thus have
$$
 \int\|v\|\,d\mu=\left\langle\xi,\int v\,d\mu\right\rangle
                      \le 2^{|I|/2}\left\|\int v\,d\mu\right\| .
                                                                    \tag{3}
$$
In the first equality one can retain both sides as extended
nonnegative scalar integrals by using the complete-line
coefficients. Integrability follows when those finitely many
integrals are finite. Formula (2) is for an individual
substitution in the original occupied wedge. No equality
between the norm of an integrated ket and the integral of
the norms has been used.

## 2. Application at the fitted real parameters

Fix $s$, and take the whole normalized auxiliary gauge
history from $N$ to $s$, including its trees, links and
repair variables. Write $d\mu$ now for the microscopic
unnormalized gauge measure times these probability
kernels. The normalization $\mathcal Z$ of target §3 is
$\int p_0\,d\mu$. At each such history apply the centered
substitution on the microscopic ket with column
$$
 B_s=(e^{z_s/2}S_s)\cdots(e^{z_{N-1}/2}S_{N-1}),
$$
using the identity at $s=N$. Denote the resulting
individual ket by $v_s^{\rm hist}$. In
[readings (1)](overlap_occupied_readings_dec24.md),
blob **a92a78a081cec9d934485e182e62f6b4763a7286**,
replace level zero by $s$. It gives precisely this ket,
including the full removal of the original contact.
Each factor is real and spin blind by
[stationary §1](overlap_occupied_stationary_dec24.md),
blob **be6db9289afcec35ad04616a858153b785a437dd**,
and [integrand §1](overlap_occupied_integrand_dec24.md).
Thus the $12V_s$ rows form $6V_s$ paired lines as in
(1), with strength one. Use the same paired basis at
the output for every history. There is no condition on
the singular values of $B_s$.

Integrate all the finer variables with links and tags at
$s$ held fixed. In (3) the vector integral is exactly the
density $\mathcal H_s$ with respect to the unweighted
output law. This follows by linearity of the exact
substitution and (1) of [reset](overlap_occupied_reset_dec24.md),
blob **24c9d1a2838b102f244d857bf10b0a29ab61f043**.
For any nonnegative multiplier $Y$ depending only on
the output links and tags, target (4) therefore gives
$$
 \begin{aligned}
  \frac1{\mathcal Z}\int Y\|v_s^{\rm hist}\|\,d\mu
       &\le K_s\int Y\,d\mu_s^{\rm ref},\\
 K_s&=\exp\left\{\left[3\log 2+C_{L,h}(1+x_s)+w_0L^{-4s}
       +\frac{C_{L,h}}{L^4-1}(1+\log x_s)\right] V_s\right\},
 \end{aligned}                                                       \tag{4}
$$
where $\mu_s^{\rm ref}$ is that output probability law.
It is enough first to prove (4) for bounded multipliers,
then use monotone convergence. This retains total
variation in the complete original gauge history. For
instance a tested linear functional on the individual
ket may be chosen **after seeing every link**, subject
only to the norm bound $Y$. On the left the norm is
taken before the first gauge integration.

## 3. Joint readings, including intermediate levels

Fix a finest observing level $s$. Extend the history to
zero by the remaining gauge kernels. This does not
change (4) since the added laws are probabilities.
For $0\le j\le s$ let $B_{j,s}$ be the part of $B_j$
ending just before $B_s$, including the same waves and
draws, so that $B_{j,s}B_s=B_j$.
The unscaled comparison column of stationary §1 has
$$
 \|S_j\|\le L^{-1/2}.
$$
In fact the scalar probability convolution has row
sum one and column sum $L^{-4}$. For the latter, the
first box has uniform residues modulo $L$ and the
remaining convolutions preserve them. Transport and
thermal signs preserve the norm of each matrix
summand. Multiply both sums by $L^{3/2}$ and use
the Schur bound. Thus by reset (1) there is one
$\rho<1$, for example $2L^{-1/2}$ after delay, with
$\|B_{j,s}\|\le\rho^{s-j}$.

For a tag $p$ take rows $f_{p,j}$ at any of these
levels, allowing arbitrary joint dependence on the
history and
$\sum_{0\le j\le s\ {\rm levels}}\|f_{p,j}\|^2\le1$.
The joint centered row on the original lattice and
its representative at level $s$ are related by
$$
       \sum_{\substack{0\le j\le s\\\mathrm{levels}}} f_{p,j} B_j
          =g_p B_s,\qquad
 g_p=\sum_{\substack{0\le j\le s\\\mathrm{levels}}}f_{p,j}B_{j,s},
 \qquad \|g_p\|\le(1-\rho^2)^{-1/2}.
$$
This is a choice of tests of the original centered
polynomial. For a list $A$ of such tags the matrix
element equals the corresponding ordered word on
$v_s^{\rm hist}$ with the rows $g_p$. Its modulus
is at most $\|v_s^{\rm hist}\|$ times the product of
the $\|g_p\|$, by the canonical anticommutators.
Summing variations with tag radii of sum at most $R$
and taking $Y=1$ in (4) gives
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int
   \sum_{\substack{A\\\mathrm{tag\ subsets}}}
       |\text{centered coefficient on }A|
               \prod_{\substack{p\in A\\\mathrm{tags}}}r_p\,d\mu
           \le K_s\exp\!\left(\frac R{\sqrt{1-\rho^2}}\right).}      \tag{5}
$$
Arbitrary additional gauge tests bounded by one can
be used independently on every coefficient. One may
also put any bounded linear map on the remaining ket
after insertions, retaining its norm factor. This
includes later substitutions on the unmeasured
stretches, since every exterior power has norm at most
one there. For a fixed torus and fixed $s$ the bound
is uniform in the ultraviolet cutoff on the sequence
of target (2).

The volume factor in (4) persists. Neither (4) nor
(5) replaces the measured ternary rows and their
joint noise by the auxiliary columns. In particular
the estimates alone leave the physical low-band
normalization open.

Finite replay from the repository root, using
[the earlier exterior checker](check_overlap_occupied_words_dec24.py)
at blob **8ba8f1d3e7b93960e147d2a84dfd42fb059f96a6**:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_division_square_dec24.py

There are 3,840 singleton square and 3,840 oriented
pair comparisons, and 90 full polynomial tests of
(1) modulo 1009. Of the 160 nonzero singleton squares,
84 occur on a zero vacuum, five on lists longer than
the physical line count and six with rank difference
four. The checks compare Fock operations with
original Berezin complementary Pfaffians, after
removing the contact on the latter side. They test
finite algebra alone.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

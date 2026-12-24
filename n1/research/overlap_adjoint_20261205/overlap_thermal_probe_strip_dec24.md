# How many resolvent directions can a changed slab affect?

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the law and height (1)](overlap_thermal_probe_target_dec24.md)
at **c990dfd27e5be7a5345c3fc63d262e87fdf848f3**.

Let two fields $U,U'$ each have marginal $\mathbb P_m$ and
agree except on bonds meeting an axial slab of at most
$\beta^{5/4}$ consecutive slices. The coupling is otherwise
arbitrary. For fixed $B>0$ put
$$
 T=t(A-\mathrm i t)^{-1},\qquad
 T'=t(A'-\mathrm i t)^{-1},\qquad
             e^{-B\beta}\le t\le\beta^{-1},
$$
where $A'=\Gamma D(U')$. For the Hilbert–Schmidt norm, summed
over all sites and slots without normalization, we prove
$$
 \boxed{\displaystyle
   \mathbb E\|T'-T\|_{\rm HS}^2
             \le C_B N^3\left(\beta^{-4/5}
                                +\ell\,\beta^{8/5}t^2\right).}       \tag{1}
$$
This also holds for the Hermitian real and imaginary parts.
In particular $\operatorname{Im}T=B_t$. The conclusion is
an average over the two fields. A simultaneous maximum over
all choices of the replacement at a given field is not used.

## 1. Counting the modes of a compression

Write $\omega=\beta^{-3/5}$ and let $d$ be the least integer
at least $C_1\beta/\omega$. Choose $C_1$ sufficiently large
below. Enlarge the given slab on both sides by $d$ slices
to get $J$ and then by another $d$ on both sides to get $I$.
Use the same letters for the orthogonal site projections.
The slabs occupy at most $C d$ slices, eventually less than
half the torus. On the range of $I$ put
$$
                      M=I A^2 I\big|_{\operatorname{ran} I}.
$$
We compress the **square on the original torus**. Write $n(u)$
for its count through $u^2$, with multiplicity and exact zeros.
For $\omega\le u\le1$,
$$
             \mathbb E n(u)\le C N^3 d u^4.                         \tag{2}
$$
Indeed for any normalized eigenvector $\phi$ in this count,
extended by zero, $\|A\phi\|^2\le u^2$. With
$P=\mathbf1_{[0,2u]}(|D|)$ we have $\langle\phi,P\phi\rangle
\ge3/4$. Sum over the list and enlarge the projection onto
it to $I$. By translation with the seam restored and
[physical spectrum (1)](overlap_path_spectrum_dec20.md),
blob **57d5f49c6b4ec5ebba4025ce433e681c31cd3d2b**,
$$
    \tfrac34\mathbb E n(u)
         \le\mathbb E\operatorname{Tr}(IP)
         =\frac{|\mathrm{sites}(I)|}{V}\mathbb E\operatorname{Tr}P
         \le C N^3 d (u+\ell^{53/4}\beta^{-5/8})^4 .
$$
The trace on the exceptional event there costs at most $12V$
times its exponentially small probability. Since
$\ell^{53/4}\beta^{-5/8}\le\omega$ eventually, this proves (2).
It applies also to the primed field.

## 2. Transmission through the outer layer

We give the polynomial estimate used to localize a possible
large inverse. Let $H_1= M+t^2$ and let $D_1$ be any fixed
constant large enough in terms of $B$ and the two bounds
on $\beta/\log N$. For each $u$ in (2) there is a polynomial
$p$ of degree at most $k=\lceil C_2\beta/u\rceil$ with
$$
 \begin{aligned}
 \sup_{u^2\le x\le2}|x^{-1}-p(x)|&\le e^{-D_1\beta},&
 \sum_{j\ {\rm powers}}|[x^j]p(x)|&\le e^{C k},\\
 \|Jp(H_1) I A^2(1-I)\|&\le e^{-D_1\beta}.                          \tag{3}
 \end{aligned}
$$
Take the degree-$k$ Chebyshev polynomial $T_k$, specified by
$T_k(\cos\theta)=\cos(k\theta)$, and set
$$
 l(x)=\frac{2+u^2-2x}{2-u^2},\qquad
 p(x)=\frac{1-T_k(l(x))/T_k(l(0))}{x}.
$$
The numerator vanishes at zero, $l([u^2,2])=[-1,1]$ and
$\operatorname{arcosh}l(0)=2\operatorname{artanh}(u/\sqrt2)
\ge\sqrt2 u$. Thus the error is at most $2u^{-2}e^{-k\sqrt2 u}$.
The recurrence $T_{j+1}=2xT_j-T_{j-1}$ after composition with
$l$ bounds the sum of coefficient moduli by $C^{k+1}$ since
$2-u^2\ge1$ and $T_k(l(0))\ge1$. Fix $C_2$ first.

For locality use the binomial series of
[projection §2](overlap_thermal_rows_projection_dec23.md),
blob **f9e3b8cf1139df9e3271854de6166fed85549e6b**.
At integer order $j$ the sign term has range $2j+1$, norm
at most $C(97/98)^j$, and uses paths of at most $2j+1$ steps.
Thus $A$ has exponentially decreasing kernel, and conjugation
by $e^{\pm c\,\mathrm{dist}(\cdot,J)}$ costs a bounded
operator norm for small fixed $c$ by the two Schur sums.
The same holds for $A^2,H_1$ since the projections commute
with the weight. In a power in (3) insert these weights,
negative on the left of each factor and positive on the right.
Restoration on $J$ and $1-I$ gives $C^{j+1}e^{-cd}$.
The sum costs at most $\exp(C' k-cd)$.
Now fix $C_1$ large enough uniformly in $u$. This proves (3).
The same sign polynomials give
$$
             \|A'-A-J(A'-A)J\|\le C e^{-cd}                        \tag{4}
$$
by retaining orders $2j+1<d-2$, since paths using a changed
bond then have both endpoints in $J$. The estimates allow a
wrap in any direction.

## 3. The two small factors

For a matrix $Y$ write $s_j(Y)$ for its singular values
in decreasing order, extended by zeros. On $I$ the original
resolvent satisfies
$$
     H_1 I T=t I(A+\mathrm i t)-I A^2(1-I)T .
$$
On the part of $M$ above $u^2$, the first summand after
$H_1^{-1}$ has norm at most $t/u$. Indeed
$I(A+\mathrm i t)(A-\mathrm i t) I=H_1$ on this space of sites,
so $H_1^{-1/2} I(A+\mathrm i t)$ is a coisometry. The remainder
from this first summand has rank at most $n(u)$.

For the second summand use $p(H_1)$ on the **whole** of $I$
and compress to $J$ by (3), using $\|T\|\le1$ and
$\|A^2\|\le1$. The difference $H_1^{-1}-p(H_1)$ has norm
at most $e^{-D_1\beta}$ above $u^2$ and costs at most $n(u)$
in rank on the complementary space. Its value there can be
arbitrarily large. We have obtained
$$
                   s_{2n(u)+1}(JT)\le C t/u .                      \tag{5}
$$
Take $D_1>B+1$. Reversing the sign of $\mathrm i t$ gives
the identical estimate for $JT^\dagger$, also on the primed
field. No comparison of two spectral bases was made.

The resolvent identity gives
$$
             T'-T=-T'J(A'-A)JT/t+E,\qquad
                         \|E\|\le C e^{-cd}/t .
$$
In the displayed product replace the left and right outside
factors by the remainders after their first $2n'(u),2n(u)$
singular directions. The rank cost of the two replacements
is at most their sum, by telescoping. Both remaining factors
satisfy (5), hence
$$
   s_{2n'(u)+2n(u)+1}(T'-T)\le C t/u^2+C e^{-cd}/t .
$$
The product at $J$ has at most $C N^3d$ nonzero singular
values. The difference itself has norm at most two. Use
the latter bound through $2n'(\omega)+2n(\omega)$, and then
the preceding bound up to the corresponding count at $2u$,
for $u=\omega,2\omega,\ldots$ below one, ending at one.
Beyond the rank of the product use just $\|E\|$.
With (2) this gives
$$
 \begin{aligned}
 \mathbb E\|T'-T\|_{\rm HS}^2
  &\le C N^3d\left(\omega^4+
       \sum_{\substack{u=2^j\omega<1,\ j\ge0\\{\rm dyadic\ heights}}}
                         (2u)^4 t^2/u^4\right)+C V e^{-2cd}/t^2\\
  &\le C_B N^3(\beta^{-4/5}+\ell\,\beta^{8/5} t^2).
 \end{aligned}
$$
For the last error use $\log V=O(\beta)$ and $d/\beta\to\infty$.
Taking Hermitian real or imaginary parts is contractive in
the Hilbert–Schmidt norm. This proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

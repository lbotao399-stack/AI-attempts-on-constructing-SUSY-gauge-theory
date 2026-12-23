# A logarithmic bound on the crossed Wilson contractions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.
Use [the thermal cubes and input main](wilson_repeated_target_dec23.md)
at bare mass zero. Put $V=N^4$. Denote by $\mathbb E_0$ the full
gauge average after integrating the original gluino and dividing by
$Z_1$ at that mass. The [bare-zero Wilson sign](wilson_equation_distributions_dec07.md)
is nonnegative. All contractions below use the skew polynomial
$P_L$ of [polynomial (1)–(3)](wilson_current_products_polynomial_dec23.md),
blob **dd3207c1df3c46414d33cbb97531842133ff708b**.

## 1. A spectral count on each gauge field

Let $D=D_W(0)$, $W=(D+D^\dagger)/2$, and $s_i(D)$ its singular
values in increasing order, with multiplicity. For the same
ordering of the eigenvalues $\lambda_i(W)$,
$$
               s_i(D)\ge\lambda_i(W)\ge0 .                         \tag{1}
$$
In [the November factorization](wilson_repeated_target_dec23.md)
the unitary in direction $\mu$ is the shift of
[Wilson (2)](../stage30_20261124/wilson/ward/current_and_ward.md).
Writing $\epsilon_\mu(x)=-1$ on the forward temporal seam and
$+1$ elsewhere, substitute
$$
 (T_\mu z)(x)=\epsilon_\mu(x)\operatorname{Ad}(U_{x,\mu})
                           z(x+\hat\mu).
$$
It is a permutation with orthogonal blocks acting identically
on the spin entries. Its inverse is its adjoint, using the
same sign at the initial site of the reversed bond. In the
increment of $D$ the spin part $\gamma_\mu(T_\mu-T_\mu^\dagger)/2$
is skew Hermitian since the gamma commutes with the shift.
Consequently
$$
 W=\sum_{\mu\ {\rm axes}}
      \left(1-\frac{T_\mu+T_\mu^\dagger}{2}\right)
   =\frac12\sum_{\mu\ {\rm axes}}
            (1-T_\mu)^\dagger(1-T_\mu).
$$
In particular no spin projector is included in a unitary shift.
For unit $z$, $\|Dz\|\ge\operatorname{Re}(z,Dz)=(z,Wz)$.
Maximize on each $i$-dimensional unit sphere and then minimize
over the subspaces. This uses the variational characterization
of $D^\dagger D$ followed by the increasing square root.

For $t\ge1$, the trace over sites, spin and color satisfies
$$
 \operatorname{Tr}e^{-tW}
 \le12\left(
    \sum_{\substack{0\le r<N\\\mathrm{circle\ frequencies}}}
       e^{-t(1-\cos(2\pi r/N))}
       \right)^4
 \le C(1+Vt^{-2}).                                                  \tag{2}
$$
Expand the exponential of the adjacency matrix with the scalar
factor $e^{-4t}$. Only closed walks modulo the periods enter
the trace. Each holonomy including its winding signs is unitary
and costs at most twelve in absolute trace. Summing the positive
scalar walk weights gives the first expression by discrete
Fourier transformation. Since $1-\cos(2\pi r/N)\ge
8\min(r,N-r)^2/N^2$, the one-dimensional sum is bounded by
$1+2\int_0^\infty e^{-8t x^2/N^2}\,dx$. Thus for $0<u\le1$,
taking $t=1/u$,
$$
                \#\{i:s_i(D)\le u\}\le C(1+Vu^2).                 \tag{3}
$$
No spin or background is removed in this count.

## 2. Estimate in the physical integral

For a spin-color block use the Hilbert–Schmidt norm. Uniformly
in the lattice site $x$,
$$
 \boxed{\displaystyle
  \mathbb E_0\sum_{y\ {\rm sites}}\|P_L(x,y)\|_{\rm HS}^2
                          \le C(1+\log\beta).}                     \tag{4}
$$
In fact on the good set of the polynomial estimate the minimum
singular value is at least $d/4$ with $d=g^{2+4/29}$. Sum (3)
over dyadic intervals $[u,2u)$ starting at $d/4$ up to one.
Their contribution to $\operatorname{Tr}(D^\dagger D)^{-1}$
is bounded by $C[d^{-2}+V(1+|\log d|)]$. Larger singular values
cost at most $12V$. Here $d^{-2}/V\to0$. Since $C$ in the
field contraction is unitary, the squared Hilbert–Schmidt norm
of $D^{-1}C^{-1}$ is that trace. The estimate for $P_L$ follows
on this set using the exponentially small operator error in
polynomial (2), with dimension $12V$.

On its complement take zero source rows in the failed-box
bound in [polynomial §2](wilson_current_products_polynomial_dec23.md),
from [transport §3 (7)](../transport_bounds_20261216/wilson/README.md)
and [signed §5 (8)](wilson_orbit_signed_dec22.md). This is the
vacuum multiplier $p_\eta$ itself, so at bare zero
$$
 \mathbb E_0\mathbf1_{G^c}
 = Z_1^{-1}\int_{G^c}|p_\eta|\,d\mu_{\rm g}
 \le C\beta^{D_1}\frac{\delta_N}{1-\delta_N},\qquad
 \delta_N=N^4\exp[-c(\beta/4)^{46/29}].
$$
At every field the trace of $P_L^\dagger P_L$ is at most
$12V(9L/100)^2$ by its dimension and the all-field operator
bound. Equivalently the sum of squares over the twelve rows
at a given site is at most $12(9L/100)^2$, since a row norm is
bounded by the operator norm. The full trace contribution
divided by $V$ on $G^c$ is therefore bounded by
$12(9L/100)^2 C\beta^{D_1}\delta_N/(1-\delta_N)$, smaller than
every fixed power of $1/N$ since $\beta=4\log N$. Thus the
full expected squared norm divided by $V$ is at most
$C(1+\log\beta)$. Translation of the original measure preserves
the oriented vacuum weight, since the shift of the thermal
seam is a conjugation by real site signs with determinant one
on the spin-color fibers. The polynomial transforms by the
same endpoint signs, which disappear in the squared norm.
Every site therefore gives the same expectation in the full
average. No translation invariance of a selected good set is
needed. This proves (4).

In particular if both $x$ and $z$ are restricted to a fixed
physical box and $\delta_i,\eta_i$ are any fixed nearest-neighbor
offsets or zero, Cauchy–Schwarz and (4) give
$$
 g^2a^4\sum_{\substack{x,z\\\mathrm{box\ sites}}}
    \mathbb E_0
     \prod_{i=1,2}\|P_L(x+\delta_i,z+\eta_i)\|_{\rm HS}
                         \le C g^2(1+\log\beta)\longrightarrow0.   \tag{5}
$$
The number of first sites costs $C a^{-4}$, even as the
physical period grows. Skew transposition allows either edge
orientation. This bound is for the crossed contractions of two
cubics. A bare bound by two powers of the inverse gap would
grow in (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

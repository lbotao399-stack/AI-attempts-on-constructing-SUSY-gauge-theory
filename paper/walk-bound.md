# A lower bound from walks of at most ten steps

[The physical pair](susceptibility.md) · [Two-link shifts](regulator.md#2-which-plaquettes-enter-the-sign-function) · [Exact arithmetic](check_susceptibility.py)

For the two contact-subtracted chiral bilinears $B_\pm$ and either
massless law, take matter period $N\ge11$ and fine plaquette distances
at most $1/1000$. Then

$$
\boxed{\displaystyle
\frac1{N^4}\sum_{x,y\ {\rm matter\ sites}}\langle B_+(x) B_-(y)\rangle
{}>\frac{5061}{5000}.}
$$

The proof uses the gauge field only through its support. One can
condition on any measurable gauge event of positive vacuum probability.
The two-point function includes coincident sites. The estimate gives
no lower bound at a prescribed physical separation.

## Why the inverse drops out of the estimate

Use the signed shifts $T_i$, Hermitian differences $s_i$ and Wilson
kernel $H_W$ of [the Wilson square](regulator.md#3-the-lower-bound-without-a-square-root-loss).
Write the Hermitian and skew parts of $\gamma_5H_W$ separately,

$$
\gamma_5 H_W=B+X,\qquad
B=3-\frac12\sum_{i\ {\rm axes}}(T_i+T_i^\dagger),\qquad
X=\mathrm i\sum_{i\ {\rm axes}}\gamma_i s_i .
$$

The [positive square root](low-modes.md#compare-the-two-positive-operators)
$A=|H_W|$ satisfies
$A^2=B^2-X^2+[B,X]$ and $(2D-1)A=B+X$.
On the invertible set, $S=D^{-1}-1$ is skew-Hermitian and

$$
 S(B+X+A)=S(2D)A=A-B-X.
$$

The test below is a polynomial of range four. Its coefficients are
a choice for this inequality. They do not enter the action.

$$
p(u)=18+14u+9u^2+2u^3,\qquad
L=\tfrac12\big[Xp(3-B)+p(3-B)X\big],\qquad L^\dagger=-L.
$$

Take the real Hilbert–Schmidt product
$\langle Y,Z\rangle=\operatorname{Re}\operatorname{Tr}(Y^\dagger Z)$.
Hermitian and skew-Hermitian matrices are orthogonal. Move the right
factor of $S$ across the product and keep the skew part of $-LX$,

$$
\begin{aligned}
-\langle L,X\rangle
 &=\langle L,S(B+X+A)\rangle\\
 &=\langle LA+LB+[X,L]/2,S\rangle,\\
\langle L,X\rangle
 &=\operatorname{Tr} X^\dagger Xp(3-B).
\end{aligned}
$$

The spin trace of an odd number of gamma matrices vanishes by
conjugation with $\gamma_5$. This kills the term $[B,X]$ in
$\operatorname{Tr} L^\dagger L A^2$ and the cross term of
$LB$ with $[X,L]$. Consequently,

$$
\begin{aligned}
2\|LA\|_{\rm HS}^2+2\|LB+[X,L]/2\|_{\rm HS}^2
={}&4\|LB\|_{\rm HS}^2+2\|LX\|_{\rm HS}^2
 +\tfrac12\|[X,L]\|_{\rm HS}^2 .
\end{aligned}
$$

For $t>0$, add the two squares of $tS+LA+LB+[X,L]/2$ and
$LA-LB-[X,L]/2$. With $d=12N^4$ the number of spin, color and
position components this gives

$$
 t^2\frac{\operatorname{Tr} S^\dagger S}{d}
 \ge 2t\,\frac{\langle L,X\rangle}{d}
 -\frac{4\|LB\|_{\rm HS}^2+2\|LX\|_{\rm HS}^2+
          \|[X,L]\|_{\rm HS}^2/2}{d}.
$$

Only polynomials in the covariant shifts remain on the right.
The order of factors in $L$ matters.

## The two free traces

If every returning transport is replaced by the identity, each
trace divided by $d$ extracts the constant Fourier coefficient,
including the spin trace divided by four. No word has length greater
than ten. At $N\ge11$ a returning word has equal numbers of positive
and negative steps on each axis. In particular its seam signs cancel.

In this calculation $u=\sum_{i\ {\rm axes}}\cos p_i$,
$B=3-u$ and $-X^2=\sum_{i\ {\rm axes}}\sin^2 p_i$ times the identity.
Write $\sigma$ for this last scalar. With normalized integral
$\int=\int_{[-\pi,\pi]^4}d^4p/(2\pi)^4$, the linear and quadratic
terms, before the factors $2t$ and minus one, are

$$
\begin{aligned}
\int \sigma p(u)&=\frac{135}{2},\\
\int \sigma\big[4(3-u)^2+2\sigma\big]p(u)^2&=\frac{858867}{16}.
\end{aligned}
$$

For a direct evaluation, each odd power of $u$ integrates to zero
against $\sigma$ or $\sigma^2$. In a monomial the average of a single
$\cos^{2j}p_i$ is $\binom{2j}{j}/4^j$ by the binomial expansion.
The axes integrate independently.

## Error per closed word

Let $a_i$ count the positive steps on axis $i$ of a returning word
of length $n=2\sum_{i\ {\rm axes}}a_i$. It can be canceled with at most

$$
\sum_{i<j\ {\rm axis\ pairs}}a_i a_j
$$

interchanges of adjacent steps on different axes. To see this,
read the word on a circle, which is legitimate by cyclicity of the
trace. Choose any axis still present. Among consecutive occurrences
of that axis there are at least two changes of sign. The shorter
intervening arc at two such changes contains at most
$\sum_{j\ne i\ {\rm axes}}a_j$ other letters. Move the two opposite
letters together and cancel them. The proposed bound decreases
by exactly this number. Induction starts at the empty word.

The gamma matrices commute with all shifts, so this cancellation
is performed on the transport word alone. Each interchange costs
at most $1/125$ in operator norm by the
[four fine plaquettes](regulator.md#2-which-plaquettes-enter-the-sign-function).
The bound also holds for a cyclic rotation since the holonomy is
conjugated. For a rotation $U$ of three real adjoint colors its
eigenvalues are $1,e^{\mathrm i\theta},e^{-\mathrm i\theta}$, hence

$$
 0\le1-\tfrac13\operatorname{Tr}U
 =\tfrac13\|1-U\|^2
 \le\frac{1}{3\cdot125^2}
 \left(\sum_{i<j\ {\rm axis\ pairs}}a_i a_j\right)^2.
$$

## Count only words of nonzero spin trace

Every letter from $X$ marks a position with a gamma matrix. A word
with an even number $m$ of marks has normalized spin trace zero
unless every axis occurs an even number of times among the marks.
Indeed a gamma matrix on an axis with odd multiplicity reverses the
sign under conjugation. In the surviving words the absolute spin
trace divided by four is one.

Each letter from $X$ or $3-B$ contributes $1/2$ in absolute value.
For fixed positions of $m$ marks, let $E_{n,m}$ be the sum of the
squared swap bounds with this weight and the spin restriction.
Counting the marks separately gives

$$
 E_{n,m}=
 \frac{1}{2^n\binom nm}
 \sum_{\substack{a_0+\cdots+a_3=n/2\\\text{axis counts}}}
 \frac{n!}{\prod_i(a_i!)^2}
 \left(\sum_{i<j\ {\rm axis\ pairs}}a_i a_j\right)^2
 \sum_{\substack{u_0+\cdots+u_3=m/2\\\text{marked pairs}}}
 \prod_i\binom{2a_i}{2u_i}.
$$

Here all counts are nonnegative and each product runs over four
axes. Choosing the mark positions among the $n$ positions and
dividing by $\binom nm$ works because permuting the letters preserves
the counts and the squared bound. No permutation of the actual gauge
matrices is used to evaluate their product.

| $n$ | $E_{n,2}$ | $E_{n,4}$ |
|---:|---:|---:|
| 2 | 0 | — |
| 4 | 3 | 9 |
| 6 | 144 | 144 |
| 8 | 4860 | 3564 |
| 10 | $268275/2$ | $178335/2$ |

Take absolute coefficients **before** combining ordered words.
In a counting polynomial $v$ tracks the number of shifts. The
linear term has two marks and polynomial $v^2p(v)$. The two-mark
part of the quadratic term has $4v^2(3+v)^2p(v)^2$.
Its four-mark part has $\tfrac52 v^4p(v)^2$, since

$$
[X,L]=\tfrac12\big[X^2p(3-B)-p(3-B)X^2\big].
$$

For example the even coefficients of the two quadratic polynomials
at degrees $2,4,6,8,10$ are
$(11664,32112,14788,1556,16)$ and $(0,810,1300,685/2,10)$.
Multiply each row by the corresponding column of the table and
divide by $3\cdot125^2$. This gives

$$
\begin{aligned}
\frac{\langle L,X\rangle}{d}
&\ge\frac{135}{2}-\frac9{15625}>\frac{6749}{100},\\
\frac{4\|LB\|_{\rm HS}^2+2\|LX\|_{\rm HS}^2+\|[X,L]\|_{\rm HS}^2/2}{d}
&\le\frac{858867}{16}+\frac{4747001}{15625}<54000.
\end{aligned}
$$

With $t=800$ the two squares give

$$
\frac{\operatorname{Tr}S^\dagger S}{N^4}
{}>\frac{12}{800^2}\left(1600\frac{6749}{100}-54000\right)
=\frac{5061}{5000}.
$$

Multiply by the massless vacuum. The [undivided singular
numerator](susceptibility.md#the-finite-identity-and-the-singular-contribution)
is nonnegative. Integrating preserves strictness because the
integrated vacuum is positive. For the free integral in the
[limiting bound](susceptibility.md), the same squares apply at each
momentum except zero. The two free traces alone give a lower bound
of $12(1600\cdot135/2-858867/16)/800^2$.

[Exact checks](check_susceptibility.py) evaluate the two free traces,
the finite counts and both errors. A rational noncommuting polar
decomposition checks the order of the factors in the two squares.
The closed-word argument is a written proof. The [shorter bound at
period three and above](susceptibility.md#a-bound-at-every-period-from-three-on)
is formalized in Lean.

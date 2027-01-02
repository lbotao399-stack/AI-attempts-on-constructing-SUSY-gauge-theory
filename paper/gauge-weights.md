# What changes when we replace the gauge action?

[November §116](november.md#plaquette-normalization) · [Ordered gluino integral](occupied.md) · [Probability of the sharp set](support.md) · [Verification](verification.md)

Step 14 needs the same limiting **normalized** correlations for two
lattice prescriptions. The [ordered coefficients](occupied.md#normalization-at-a-zero)
agree at each admissible field. Two differences remain in the gauge
integral. The action changes even inside the sharp set, and the
smooth measure also integrates fields outside it.

## The polynomial for one plaquette

In [November (116.4)–(116.5), p. 928](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=928)
the trace is divided by the dimension of the defining representation.
For $u\in\mathrm{SU}(2)$ the two eigenvalues are
$e^{\mathrm i\theta},e^{-\mathrm i\theta}$. Thus the chord $r$,
Wilson action $w$ and curvature $F$ satisfy

$$
\begin{aligned}
r(u)^2&=\tfrac12\|u-1\|_{\mathrm F}^2
        =\|u-1\|_{\rm op}^2=2-\operatorname{tr}u,\\
w(u)&=1-\tfrac12\operatorname{tr}u=1-\cos\theta=\tfrac12 r(u)^2,\\
F(u)&=\tfrac12(u-u^\dagger),&
F(u)^2&=-\sin^2\theta\,1=-(2w-w^2)1 .
\end{aligned}
$$

The trace subtraction in $F$ vanishes. With
$\|F\|^2=-\operatorname{tr}F^2/2$, direct substitution gives

$$
\begin{aligned}
Q(F)&=-\frac{\operatorname{tr}F^2}{4}
       +\frac{\operatorname{tr}F^4}{16}
       =\frac{2w-w^2}{2}+\frac{(2w-w^2)^2}{8},\\
w-Q(F)&=\frac{w^3(4-w)}8=\frac{r^6(8-r^2)}{128},\\
\frac{r^6}{32}&\le w-Q(F)\le\frac{r^6}{16}.
\end{aligned}
$$

Both bounds hold on the whole group. At $u=-1$, curvature alone
gives zero and the Wilson action is two.

**How to check the quartic term in Lean.** The imported code uses
a fourth derivative of the Wilson action in inverse curvature
coordinates. Restrict that function to the line $sX$ and call its
value $f(s)$. Near zero,

$$
2f(s)=f(s)^2+s^2\|X\|^2,\quad f(0)=f'(0)=0,\quad
f''(0)=\|X\|^2,\quad
2f^{(4)}(0)=6 f''(0)^2 .
$$

Thus $f^{(4)}(0)/4!=\|X\|^4/8$. This identifies the actual
[tensor in the port](../formal/overlay/Paper/PlaquettePrice.lean#L101-L148).
The computation at $-1$ uses the polynomial, without extending the
inverse coordinate chart.

For direct coefficient $0<d\le1$ the two contributions to the
[conjugation average](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vale/Bob.lean#L13-L14)
agree since $w(\bar u)=w(u)$. The sum below counts positive
plaquettes once, with the two axes in increasing order. The
[action in the initial density](../formal/overlay/Paper/Flow.lean#L34-L40)
is

$$
S_g(U)=\sum_{\substack{p\\\text{positive plaquettes}}}
\left[w(U_p)-(1-d)\frac{r(U_p)^6(8-r(U_p)^2)}{128}\right].
$$

On the closed set $A_t$ where every $r(U_p)\le t$, the lattice
has $N$ matter sites and $2N$ fine sites in each direction. Counting
$6(2N)^4=96N^4$ faces gives, for $\beta\ge0$,

$$
0\le\beta\sum_{\substack{p\\\text{positive plaquettes}}}w(U_p)
-\beta S_g(U)\le 6N^4\beta(1-d)t^6 .
$$

## One shift of the inverse coupling

The [target](../formal/overlay/Paper/Target.lean#L29-L44) fixes a smooth
cutoff $c(u)=k(\operatorname{tr}u)$ with $k(2)>0$.
For $s=r(u)^2$ the logarithm of the cutoff is $\log k(2-s)$.
Its derivative at zero is $a=-k'(2)/k(2)$. By Taylor's theorem there
are $\rho>0$ and $C\ge0$, depending only on $c$, such that for
$r(u)\le\rho$,

$$
c(u)>0,\qquad
\left|\log\frac{c(u)}{c(1)}-a r(u)^2\right|\le C r(u)^4 .
$$

Take the target inverse coupling $\beta_0=\beta+2a$. Subtract
the logarithm at the identity from the logarithm of its plaquette
factor. The coefficient of $r^2$ is exactly
$-\beta_0/2+a=-\beta/2$. Writing $W_{\beta_0,c}$ for the target
Wilson weight, [common_weight](../formal/overlay/Paper/TraceShift.lean)
therefore gives, on $A_t$ for $0<t\le\rho$,

$$
\left|-\beta S_g(U)-
 \log\frac{W_{\beta_0,c}(U)}{W_{\beta_0,c}(1)}\right|
\le96N^4\left(Ct^4+\frac{\beta(1-d)t^6}{16}\right).
$$

The shift is independent of the lattice size. The bound on the
right still grows with the number of plaquettes. Matching the
quadratic coefficients alone does not fit the running coupling.

## The exact comparison after integration

Use any $\beta_0$ and $t>0$ for which $W_{\beta_0,c}$ is positive
throughout $A_t$. The [relative weight](../formal/overlay/Paper/Reweight.lean)
is given by cases so there is no division on a zero of the cutoff.

$$
R(U)=
\begin{cases}
 e^{-\beta S_g(U)}/W_{\beta_0,c}(U)&U\in A_t,\\
 0&U\notin A_t .
\end{cases}
$$

The set is compact and $R$ is bounded and measurable at each fixed
lattice size. Write $\langle\cdot\rangle_{\beta_0,c}$ for the
normalized target integral including the gluino. With the
[initial projection and repair hypotheses](occupied.md#what-can-be-integrated),
[transfer_word](../formal/overlay/Paper/GaugeTransfer.lean) gives for
every ordered polynomial $O$ with bounded measurable link coefficients

$$
\begin{aligned}
\langle O\rangle_{A_t}
&=\frac{\langle RO\rangle_{\beta_0,c}}
        {\langle R\rangle_{\beta_0,c}},
&\langle R\rangle_{\beta_0,c}&>0,\\
\left|\langle O\rangle_{A_t}-\langle O\rangle_{\beta_0,c}\right|
&=\frac{\left|\langle RO\rangle_{\beta_0,c}
  -\langle O\rangle_{\beta_0,c}\langle R\rangle_{\beta_0,c}\right|}
 {\langle R\rangle_{\beta_0,c}} .
\end{aligned}
$$

Here $\langle\cdot\rangle_{A_t}$ uses the sharp weight
$\mathbf 1_{A_t}e^{-\beta S_g}$. Indeed multiplying $W_{\beta_0,c}$
by $R$ gives this weight before the ordered Berezin coefficient is
taken. The vacuum is positive after integration. No inverse Pfaffian
is used.

For [the forbidden orders](ordered.md) this quotient is exactly zero
once the radius is small enough. For the remaining physical
insertions Step 14 requires convergence to zero, with the field and coupling calibrations
tracked on the same trajectory. [Taking the supremum over all
bounded gauge tests would fail](support.md). The [same comparison
with the unobserved links integrated out](readings.md) uses only ten
matrices per site. Its normalized second moment still diverges.

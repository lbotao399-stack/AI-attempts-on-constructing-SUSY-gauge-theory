# Measuring the first lifting and the vacuum distribution with positive sector weights

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Keep the physical and finite-period
inputs of [Volume transport](volume-transport.md). In §4 add the
hypotheses of [First arrow](first-arrow.md). We give a reading
on the original all-AP lattice. It has no fitted local contact,
including when the contact overwhelms the physical part of an
unweighted sector. All limits below use the cutoff first, then
the period, along the selections in those inputs.

## 1. One harmonic

Write $V=L^4$. Use the mass and index convention in
[Sectors §1](sectors.md), reflecting **all** marks and sector
signs together if required. Use the positive saturated measure
\[
     d\mu_k=M_k\,d\Pi_k,\qquad
     M_k=\frac{(2k)! z^{2k} R_k}{V^{2k}R_0}.
\]
This is an unnormalized measure on ordered positions, including
coincidences, divided by the original vacuum. Use zero measure
if a sector is empty. Here $R_k$ is the leading mass coefficient
before multiplication by $z^{2k}$. In the ultraviolet convention
of [Bare calibration (1)](bare-calibration.md) take $z=\sqrt3
a/\mathsf b$, with the corresponding $\xi=\xi_{\rm uv}$.
A finite change from the reference convention rescales the
pair subtraction by the square of the same factor. Equivalently
use (2) there first, including on repeated polarized bare marks,
and take its bounded scalar conversion in the ordered limits.

For a nonzero reciprocal vector $p=2\pi m/L$ put
\[
 \begin{split}
   H(p)&=\int (1-\cos(p\cdot(x-y)))\,d\Pi_1(x,y),\\
   I(p)&=\int (1-\cos(p\cdot(x-y)))\,d\mu_1(x,y).
 \end{split}
\]
Take $H=0$ for an empty sector. We prove, uniformly over
$0<|p|\le P$ for any **fixed** physical $P>0$,
\[
   \boxed{\qquad I(p)\longrightarrow \xi,\qquad
      \int \cos(p\cdot(x-y))\,d\mu_1(x,y)=\lambda+o(1).\qquad}     \tag{1}
\]
Here $\lambda=2c/V$ of [Volume law (1)](volume-law.md).
These are absolute errors, even for unbounded $\lambda$.
The first integral can be taken with the nonnegative weight
inside the kernel sum. No difference of two large integrated
quantities needs to be evaluated.

If $\xi>0$ then, at any of these nonzero momenta,
\[
 \begin{aligned}
 H(p)&=\frac{\xi}{\xi+\lambda}+o(1),\\
 \frac{2R_0R_2}{R_1^2}
      &=1-\frac23 H(p)^2+o(1),\\
 \frac{R_k R_0^{k-1}}{R_1^k}
      &=\frac{2^k}{(2k)!}\sum_{j=0}^k
            \frac{(2k)!}{(2j)!\,2^{k-j}(k-j)!}
                 H(p)^j(1-H(p))^{k-j}+o(1).                       \tag{2}
 \end{aligned}
\]
Indeed $M_1=\xi+\lambda+o(1)$ by Volume law and Volume transport.
Division is now allowed, and (2) follows from Volume law (4).
In particular the shape of just the signed **one-unit** sector,
without its total weight or $z$, predicts the limiting ratios,
also along subsequences. The two-branch value requires $H\to1$.
The value of $H$ on the physical tail is not assumed.

There is a small kernel formula for the shape. Compress the
two real multipliers $\cos(p\cdot x),\sin(p\cdot x)$ to the
two-dimensional quaternionic zero space on the saturated stratum.
Call the matrices $A_c,A_s$. Then exactly
\[
           H(p)=1-\mathbb E_1
                 [\det_{\mathbb H} A_c+\det_{\mathbb H} A_s] .       \tag{3}
\]
Indeed two equal tests in the polarized measure give the
determinant itself, by the factor $1/2!$. This applies to
signed real functions by linearity in the test slots.
The cosine difference identity proves (3). The determinants
need not be positive separately. The original form of $H$
is in $[0,2]$ on every nonempty finite sector.

## 2. Fourier coefficients and removal of all pair diagonals

For fixed $d=2k$ polarize the bare mass series with input
$\sum_{i=1}^d t_i f_i/V$ as in Volume law §2. The coefficient
of $t_1\cdots t_d$ is the integral of the tensor product of
the $f_i$ against $\mu_k$. Define $\widetilde\mu_k$ by
polarizing after multiplication by
\[
              \exp\left(-\frac{c}{V^2}
                         \int\left(\sum_i t_i f_i\right)^2\right).
\]
This is a finite signed measure at cutoff, using continuous
diagonal integrals and lattice evaluation for the bare factors.
It can have large total variation. For every fixed $P$, uniformly
for $|p_i|\le P$ on the reciprocal grid, we have
\[
 \boxed{\quad
     \int e^{i\sum_i p_i\cdot x_i}\,d\widetilde\mu_k
                   =\xi^k\,{\bf1}_{p_1=\cdots=p_d=0}+o(1).
       \quad}                                                       \tag{4}
\]
To see this, use the same radial unit bump $\phi$ for all
slots, supported so close to zero that its Fourier transform
is at least $1/2$ on the indicated ball. Periodize it.
Convolution of $\widetilde\mu_k$ in every variable has density
$\widetilde F_k$ with respect to the product of the uniform
probability measures, in Volume law (5). This equality is
exact at the regulator and includes the continuous integrals
in the exponential.

In those probability measures $\widetilde F_k$ converges to
the constant $\xi^k$ in $L^1$ in the ordered sense. In fact,
on configurations separated in one time coordinate by
$\delta L$ the scalar subtraction has no effect eventually.
At fixed period the bare separated bump readings converge
uniformly on this compact family of translates by the
seminorm bounds of Volume law §2. Then Volume transport (1)
gives uniform convergence there in the period. The complement
has measure at most $2\binom d2\delta$ and the full subtracted
readings are uniformly bounded in the ordered limsup by
Volume law (5). Let $\delta$ decrease. This proves the asserted
$L^1$ result. Its Fourier error is uniform in **all** modes.
Divide by the product of bump transforms on the chosen band
to obtain (4). This avoids using weak convergence on a varying
unbounded set of tests.

The difference $\mu_k-\widetilde\mu_k$ is supported on the
union of the exact pair diagonals, since every term of the
nonconstant part of the scalar exponential contains a pair.
Consequently any trigonometric polynomial $T_L$ vanishing on
that union, with each slot frequency bounded by $P$ and sum
of absolute Fourier coefficients bounded independently of $L$,
satisfies
\[
       \int T_L\,d\mu_k
         =\xi^k\int T_L\,d{\rm unif}^{\otimes d}+o(1).              \tag{5}
\]
There is no factor growing with $c$ in this error. At $k=1$
take the positive weight of (1). For the second equality
of (1) the diagonal part at two slots is exactly $\lambda$
times the uniform probability on the diagonal. These arguments
use $\xi\ge0$, including zero.

## 3. A bounded positive weight for each sector

Choose integers $M=M(L)\to\infty$ with $M/L$ bounded. For
example $M=\lfloor L\rfloor$ in fixed physical units. With
$t_i$ the first coordinate of mark $i$ define
\[
 K_M(t)=\left|\frac1M\sum_{a=0}^{M-1}e^{2\pi i a t/L}\right|^2,
 \qquad
 T_{L,k}=\prod_{i<j}\big(1-K_M(t_i-t_j)\big).
\]
The product is in $[0,1]$ and vanishes whenever two marks
coincide. Each slot frequency has magnitude at most
$2\pi(d-1)M/L$, and each individual kernel has nonnegative
Fourier coefficients summing to one. Thus the absolute
coefficient sum of the product is at most $2^{\binom d2}$.
Its uniform mean differs from one by at most $\binom d2/M$
by the union bound and the zero mode of $K_M$. Hence
\[
   \int T_{L,k}\,d\mu_k\to\xi^k,\qquad
   \int T_{L,k}f(x_1/L,\ldots,x_d/L)\,d\mu_k
                 \to\xi^k\int f\,d{\rm unif}_{1}^{\otimes d}        \tag{6}
\]
for any continuous $f$ on the product of unit tori. First
take fixed Fourier polynomials in the scaled positions by (5).
Then use uniform approximation and positivity of the weighted
measure with bounded mass. Thus for $\xi>0$ the selected marks
after positive weighting become independently uniform at the
scale of the box. With $R_k^*=R_k\int T_{L,k}\,d\Pi_k$ and
$R_0^*=R_0$, the ratios of these weighted readings converge to
$2^k/(2k)!$ by (6). This does not replace the unweighted ratios
in (2).

One can also recover the unweighted weak limits at $\xi>0$.
For each matching of a subset of the labels into $s$ pairs
give it weight proportional to
$\lambda^s\xi^{k-s}$. Choose an independent uniform point for
each pair and each singleton, using the same point for the two
members of a pair. The resulting probability on the unit tori
and the scaled $\Pi_k$ differ by $o(1)$ on every continuous
test. Indeed restore the exponential of §2. Each pair supplies
$\lambda$ times its uniform diagonal law, while the remaining
Fourier coefficient is given by (4). The resulting error
$ o((1+\lambda)^k)$ is harmless because the total sum of
weights is bounded below by a positive constant times
$(1+\lambda)^k$, using the empty and the perfect matchings.
Approximation by Fourier polynomials finishes the proof.
This weak assertion does not require the stronger local
transport hypothesis in Volume law §5.

## 4. Absolute normalization of the first image from the original AP sum

Use $S=S^{\rm uv}$ in the reflected first-arrow conventions,
and normalize the source by the filtered secondary construction
of [Weight four (2)](weight-four.md) in those units. At
$p_L=2\pi e_1/L$, let $D_L(x,y)=1-\cos(p_L\cdot(x-y))$.
Then the coefficient of $X$ in $qY_{\rm sec}$ equals
\[
 \boxed{\quad
 -\lim_L\lim_N
       \frac{6a^2 R_1}{\mathsf b^2 L^8 R_0}
                          \int D_L\,d\Pi_1 .
       \quad}                                                       \tag{7}
\]
The limit notation here and below allows ordered limsup of
absolute errors if individual unnormalized factors lack a
limit. Indeed $M_1=6a^2 R_1/(\mathsf b^2 L^8 R_0)$ by the
factorial and the two ultraviolet marks. Equation (1) and the
secondary identity give (7). No zero-mode independence is used.
On independently fixed source and target lines multiply (7)
by $d_Y/(l u-k p_X)$, where $d_Y$ is the translation obstruction
of the chosen source and $p_X$ denotes the $X^2$ coefficient,
using exactly [First arrow (1)](first-arrow.md). These are
measurements on the diagonal charge. The nonvanishing input
there is required for that conversion. At higher orders (6)
measures the $k$-th power of the negative of (7) with one
positive sector weight.

The expression (7) uses the physical chiral square identity
and a specified normalization of its primitive. It does not
evaluate a finite numerical integral, match an independent
collective-coordinate subtraction, or supply a positive
lower bound. The isolated harmonic $H$ measures a relative
shape only. Determining the full charge also needs the other
filtered images and the physical comparison hypotheses.

[Exact checks](test_np_sector_harmonics.py) include independently
large diagonal weights, the mass factorials, the compression
formula and the multi-mark Fourier cutoff.

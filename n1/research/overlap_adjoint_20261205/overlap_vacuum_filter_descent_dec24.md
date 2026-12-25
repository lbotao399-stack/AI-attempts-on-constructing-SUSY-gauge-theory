# Smooth filtering below the physical strength in original vacuum units

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 Pacific time.
Input main **7afa2e8f7ca43933ed5905b5694939c602aecaa6**.
Use [the compensated filter](overlap_compensated_cayley_filter_dec24.md)
and [the invariant sorted weights](overlap_zero_transfer_weights_dec24.md).

## 1. Discarded Cayley inverse

Keep the physical rows $Q$, fixed terminal rank $r=4m$,
$\rho=2/(b+1)$, and the original gauge measure.
Take $N=32b$, $a=(32\cdot3^j)^{-1}$, $b=3^i$, $i\ge j$,
on the logarithmic family of [zero transfer §1](overlap_zero_transfer_laws_dec24.md).
In particular $\rho/a\le64$. The algebra applies fieldwise without a choice
of running coupling.

Write $S=D^+-(1-\Pi_0)$ for the Cayley inverse and
$f_h=(1+D^\dagger D/h^2)^{-1}$, where $D$ is the massless overlap.
The trial uses $f_hS$ with exact determinant compensation.
The discarded part satisfies
$$
 E_h=(1-f_h)S=\frac{D^\dagger-D}{2(D^\dagger D+h^2)}.
$$
This follows from $(D^\dagger D)D^+=D^\dagger$ and
$\operatorname{Re}D=D^\dagger D$, also on the kernel.
For spectral height $h_0\ge h$ use $B_{h_0}=h_0^2/(D^\dagger D+h_0^2)$.
At singular value $x$,
$$
 |E_h|^2=\frac{x^2(1-x^2)}{(x^2+h^2)^2}
                     \le h^{-2}\frac{h_0^2}{x^2+h_0^2}.
$$
For the inequality replace $h_0$ on the right by $h$ and use
$x^2(1-x^2)\le x^2+h^2$. Put $T=\operatorname{Tr}(QB_{h_0}Q^\dagger)\in[0,r]$.
If $Q_H$ reads the complement of the detected kernel image, then
$$
 \boxed{\quad
 \|\rho Q_H E_h Q_H^\dagger\|_{\rm HS}^2\le(\rho/h)^2T.\quad}      \tag{1}
$$
This uses contractivity of $Q_H$ and sums over its rows.
The right side keeps all original rows and bounds operator norm squared too.

Take $h_0=e^{-b_0\beta}$ as in sorted weights §1, with $0<b_0<\pi^2/3$,
and write $\ell=1+\log\beta$, $\epsilon=10^{-8}$.
Let $d_s(a)$ and $D_s(a)=\int d_s(a)d\mu_\beta$ be the scalar weights
of sorted weights (1), which fill the first $s$ quartets through $a$.
In $\mathbb W_s=d_s(a)d\mu_\beta/D_s(a)$, with $\mathbb W_0=\mathbb P_0$,
apply the invariant mixture argument of sorted weights §1 to each
physical row, using the first bound in
[descent (1)](overlap_zero_transfer_cells_dec24.md).
For each fixed $s\le m$ it gives
$$
 \mathbb E_{\mathbb W_s}T\le C r\ell\beta^{-\epsilon/8}             \tag{2}
$$
since $m\le N^2$ eventually. These are invariant scalar laws.
Neither spectral height is an action mass.

## 2. Absolute comparison in the first degree

Let $c_k$ and $\widehat c_k$ be the coefficients of $z^k$ at one field
in the physical and compensated polynomials evaluated at $\rho\sqrt z$.
Thus $c_0=\widehat c_0=p_0$. Write $\|\cdot\|_{2,0}$ for
$L^2(d\mu_\beta/Z_0)$. For the degree-one densities,
$$
 \boxed{\quad
 \|\sqrt{c_1}-\sqrt{\widehat c_1}\|_{2,0}
       \le \frac{\rho}{2h}\sqrt{\mathbb E_{\mathbb P_0}T}
       \le C\sqrt{r\ell}(\rho/h)\beta^{-\epsilon/16}.\quad}         \tag{3}
$$
At invertible fields the square root of the first coefficient is
$\sqrt{p_0}\|\rho QSQ^\dagger\|_{\rm HS}/2$ by
[the terminal chiral response (3)](terminal_quadratic_response.md).
Use the reverse norm inequality and (1). At a detected exact quartet
the first densities agree by the common forced kernel factor.
Larger kernels and undetected kernels give zero on both sides.
The bound also holds under a multiplier in $[0,1]$ without dividing
by its probability. Reverse $L^2$ triangle bounds the difference of
square roots of the normalized integrals.

Taking $h=\rho\beta^{-\epsilon/32}$ gives an error
$C\sqrt{r\ell}\beta^{-\epsilon/32}$. It has $h\le h_0$ eventually
since $a/h_0\to0$. A second omission within the trial, of positive
$x>w=\rho\beta^{-\epsilon/64}$, has regular matrix error
$\rho h^2/w^3=\beta^{-\epsilon/64}$ by the compensated filter (2).
In degree one apply the same reverse triangle with the unchanged
forced kernel factor. The additional root error is at most
$\sqrt m\,\beta^{-\epsilon/64}$. Both windows shrink relative to $\rho$,
and the result in original vacuum units requires no upper bound on the
retained first coefficient.

## 3. Higher degrees use the preceding sorted weight

On a detected field let $f=\dim\ker D/4$. Sort fine quartet singular
values $x_1\le x_2\le\cdots$ including zeros.
The $j$th regular Kramers singular amplitude of the compressed
chiral Cayley block multiplied by $\rho$ is at most $\rho/x_{f+j}$
by the two chiral row contractions and singular-value interlacing.
The same holds for $f_hS$ since $0\le f_h\le1$.
For $f\le s$ the degree-$s$ expansion has a common prefactor with
the nonzero vacuum determinant, $\rho^{2f}$ and the kernel image
volume at most one. Each term is bounded by
$\rho^{2s}\prod_{j>s}x_j^2$ after canceling the first $s-f$ nonzero
quartets. Consequently
$$
 0\le c_s,\widehat c_s\le \binom{m}{s}(\rho/a)^{2s} d_s(a).         \tag{4}
$$
With at least $s$ quartets through $a$, dividing the scalar product
by $d_s(a)$ costs $a^{-2s}$. With fewer, every additional deletion
costs at most $a^{-2}$. The coefficients vanish when $f>s$ or a kernel
is undetected. The bound applies throughout linear interpolation of
the two sorted amplitude lists, since each $\rho/x_{f+j}$ cap persists.

At grade $k$ the coefficients agree for $k=f$ and vanish for $k<f$.
For $k>f$, form the vector of all products of $k-f$ interpolated
amplitudes out of $m-f$ amplitudes, padding with zeros.
Its norm times the square root of the common prefactor gives the
interpolated coefficient root. Each amplitude derivative is at most
$(\rho/h)\sqrt T$ in modulus by Weyl and (1).
After differentiating a product, Cauchy–Schwarz costs $k-f$ in the
square. A product with one fewer amplitude occurs in $m-k+1$ larger sets.
The squared derivative norm is bounded by $(k-f)(m-k+1)(\rho/h)^2T$
times the elementary symmetric polynomial of squared amplitudes at
the preceding degree. Integrate this derivative, apply (4) at $k-1$
with the same prefactor, and use (2) in $\mathbb W_{k-1}$. This gives
$$
 \boxed{\displaystyle
 \|\sqrt{c_k}-\sqrt{\widehat c_k}\|_{2,0}
 \le C_r \sqrt{\ell}(\rho/h)\beta^{-\epsilon/16}
                         \sqrt{D_{k-1}(a)/Z_0},\quad 1\le k\le m.} \tag{5}
$$
The same $h=\rho\beta^{-\epsilon/32}$ works in all degrees.
The estimate uses one gauge density power and no upper bound on either top mass.
The derivative argument also permits omission of $x>w$ from §2.
Both endpoints satisfy (4) with the same exact null factor.
Its additional cost is at most
$C_r\beta^{-\epsilon/64}\sqrt{D_{k-1}(a)/Z_0}$ by the deterministic bound.

## 4. One-power transfer for the count statistics

Normalize the joint density of field and centered degree by its total mass.
Both unnormalized masses in $Z_0$ units are at least one.
The normalized square-root distance is at most twice the unnormalized
distance by reverse triangle for the masses and the triangle inequality.
Thus (5) bounds this distance by
$$
 C_r\sqrt{\ell}(\rho/h)\beta^{-\epsilon/16}
                  \left(\sum_{s=0}^{m-1}D_s(a)/Z_0\right)^{1/2}.   \tag{6}
$$
Two conditional degrees at the same field use the root array
$v\otimes v/\|v\|$ if the array for one degree is $v$.
Use zero at $v=0$. For nonnegative arrays $v,w$ with normalized
inner product $c$, the squared distance after this mapping is
$(\|v\|-\|w\|)^2+2\|v\|\|w\|(1-c^2)$.
It is at most twice the original squared distance, including at zero arrays.
Total variation is bounded by square-root distance.

For the [raw forward count](overlap_two_list_forward_gate_dec22.md)
the uncentered polynomial at strength $t$ is $(1+t)^{r/2}$ times
the centered one at $\rho=t/(1+t)$.
A centered degree $j$ gives raw count $2j$ plus a binomial count
with $r/2-2j$ trials of probability $\rho$. Apply this conditional
law to both lists. It contracts total variation and retains count
multiplicities with one physical gauge density. A one- or two-loop
estimate for the trial still requires the within-fine variance,
discarded means, coarse bias and predictor size.
The comparison does not supply the $\beta^{-3/50}$ prediction gain.

Thermal modes at $x$ proportional to $\rho$ are attenuated.
The error (3) pays for them in original vacuum units, retaining
accidental and charged exact saturation. An individual deeper quartet
can stay below $w$, beyond what clipped pressure controls.
In an algebraic fixture where such a quartet is invisible to $Q$ and the
rows read only identity modes, every positive physical degree is zero,
while $d_1(a)/p_0=a^2/x^2$ for its singular value $0<x<a$.
Thus a bound on the physical lower coefficients alone cannot replace
the sorted ratios in this argument.
The retained first coefficient and the sorted ratios in (6) remain open.
The row estimate uses the #818 thermal family. Its extension to
[the tuned bare coupling](overlap_occupied_trajectory_dec24.md)
needs a separate gauge estimate. C14.2 and C18 remain partial.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_vacuum_filter_descent_dec24.py

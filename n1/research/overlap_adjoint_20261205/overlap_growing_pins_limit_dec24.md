# A strictly positive scalar increment per retained cell

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the integrated comparison (1)–(5)](overlap_growing_pins_pressure_dec24.md)
through **515f1128233ed154c5316376efa9bd4db8eb074a**.

## 1. Thermal aliases

In the notation of [joint body §1](overlap_joint_body_dec24.md)
put $s_h=(1+h^{-1})/2$, $x_h=2/(h+1)$,
$p_h=T_h/s_h^{6V_h}$ and $Z_h=\int p_h\,d\mu_\beta$.
These are the existing contact-normalized scalar and its integral.
Keep $b=3h\le\beta^{\kappa/4}$ with $h\ge3$ a ternary width.
First take zero mass and identity links. For the thermal
momenta $p$ of the side $n=N/h$ torus choose spatial
multiples of $2\pi/n$ and temporal odd multiples of
$\pi/n$ in $[-\pi,\pi)^4$. In particular $p\ne0$.
Use the Euclidean metric in momentum space. With
$z=p+2\pi l$ for $l\in\mathbb Z^4$, write
$$
 \begin{aligned}
 w(z)&=\prod_{\mu\ \mathrm{axes}}
        \left(\frac{2\sin(z_\mu/2)}{z_\mu}\right)^2,\qquad
 w_h(z)=\prod_{\mu\ \mathrm{axes}}
        \left(\frac{\sin(z_\mu/2)}{h\sin(z_\mu/(2h))}\right)^2,\\
 a(k)&=-1+\sum_{\mu\ \mathrm{axes}}(1-\cos k_\mu),\qquad
 \omega(k)=\sqrt{a(k)^2+|\sin k|^2}.
 \end{aligned}
$$
Here $a(k)$ is the Wilson scalar, $\sin k$ the vector
of four sines. Use the continuous values at zero.
For the finite sum restrict to $k=z/h\in[-\pi,\pi)^4$.
The real vectors multiplying $-\mathrm i\gamma$ in the
Euclidean Clifford contraction and its limit are
$$
 \begin{aligned}
 Y_h(p)&=x_h\sum_{\substack{l\in\mathbb Z^4,\ z/h\in[-\pi,\pi)^4\\
                              \mathrm{thermal\ aliases}}}
            w_h(z)\frac{\sin(z/h)}{\omega(z/h)+a(z/h)},\\
 Y(p)&=4\sum_{\substack{l\in\mathbb Z^4\\\mathrm{aliases}}}
                      w(z)\frac{z}{|z|^2}.
 \end{aligned}                                                       \tag{1}
$$
The finite expression is exactly $x_h Q_h(D^{-1}-1)Q_h^T$
with $-\mathrm i\gamma$ contracted back in, by
[thermal aliases §1](overlap_terminal_aliases_dec13.md),
blob **02b0d415729e337beb8797db8ba1a182a139bbda**.
It is anti-Hermitian. The identity
$p_h(1)/p_0(1)=|\det(1+x_h Q_h(D^{-1}-1)Q_h^T)|^{1/2}$
uses $p_0(1)=\operatorname{Pf}(CD(1))$ for the original
free vacuum. The twelve singular values per momentum
of the matrix in the determinant all equal
$\sqrt{1+|Y_h(p)|^2}$. Thus the exponent is three:
$$
       V_h^{-1}\log\frac{p_h(1)}{p_0(1)}
      =\frac3{n^4}\sum_{p\ \mathrm{thermal\ momenta}}
                         \log(1+|Y_h(p)|^2).                        \tag{2}
$$

## 2. A uniform integral limit

For the constant
$$
  \mathcal I=\frac3{(2\pi)^4}
     \int_{[-\pi,\pi)^4}\log(1+|Y(p)|^2)\,d^4p
$$
we have $0<\mathcal I<\infty$ and
$$
 \left|V_h^{-1}\log\frac{p_h(1)}{p_0(1)}-\mathcal I\right|
                                \le C(h^{-1}+n^{-1}).               \tag{3}
$$
Indeed, at all nonzero principal $k$,
$$
 \left|\frac{\sin k}{\omega(k)+a(k)}-\frac{2 k}{|k|^2}\right|
                                                   \le C|k|.
$$
Use $\omega(k)+a(k)=|\sin k|^2/(\omega(k)-a(k))$
near zero and smoothness away from zero. The denominator
can vanish only at zero. The finite weights sum to one by
coisometry. On the finite range
$$
 0\le w_h(z)-w(z)\le C h^{-2}|z|^2 w_h(z)
$$
by the product of the four squared sinc functions in
$w/w_h$, interpreted by continuity. The sum of $w(z)$
is at most one by exhausting the ranges. It follows that
$$
 |Y_h(p)-Y(p)|\le C h^{-1}(1+|p|^{-1}).
$$
In detail the symbol error costs $C/h$,
the leading factor $4h/(h+1)$ instead of four costs
$C/(h|p|)$, the weight error costs at most
$C h^{-2}\sum_{l\ \mathrm{finite\ aliases}}w_h(z)|z|\le C/h$,
and the omitted aliases have $|z|\ge\pi h$.
The gradient norm of $\log(1+|y|^2)$ in the real vector $y$
is at most one. The thermal grid mean of $1/|p|$ is
bounded uniformly by shell counting, including the first
shell at distance at least $\pi/n$.

Off zero the limiting series is periodic and differentiable.
For the terms $l\ne0$ in the principal cube, $|z|\ge\pi$.
The weight and its first derivatives are bounded by
$C\prod_{\mu\ \mathrm{axes}}(1+|l_\mu|)^{-2}$, so the
series of those terms and of their first derivatives
converge uniformly. The zero alias gives
$|Y(p)-4p/|p|^2|\le C$ near zero, proving strict positivity
of $\mathcal I$ and integrability of its logarithmic
singularity. The gradient norm of the log integrand is at
most $C(1+|p|^{-2})$. Tile the momentum torus by cubes of
side $2\pi/n$ centered on the thermal points. The cubes
within $8\pi/n$ of zero cost at most $C n^{-4}(1+\log n)$
in the integral and the sum. On the others use the gradient
bound times $C/n$, summing the suprema of $1+|p|^{-2}$
times cube volume by four-dimensional shells. This proves (3).

## 3. Actual scalar and original factor

At all $0\le m\le1$, use $Z_h,Z_b$ at the **same** mass.
Then
$$
 \boxed{\displaystyle
  \left|\frac1{V_b}\log\frac{Z_h}{Z_b}-80\mathcal I\right|
         \le C\left(\beta^{-\kappa/3}+h^{-1}+b/N+b m\right).}       \tag{4}
$$
At zero mass apply pressure (5) and cancel the same free
vacuum in the two uses of (3). The factors $s_h,s_b$
are independent of the links. Since $V_h/V_b=81$, the
coefficient is $81-1$. For the change in mass it suffices
by pressure (5) to compare the two **flat** increments.
In the interpolation of pressure §1 the inverse at identity
has norm at most $C b$ at every mass, and
$\|\partial_m L_b\|=\|1-D\|\le1$. Thus
$|\partial_m d_X^0|\le C b^2\|R_X(1)\|_1\le C b$
with the trace norm in this display. Integrate in mass
and along the straight parameter segment and divide by $V_b$.
This avoids differentiating a massless physical vacuum ratio.

For the literal integrated body the left side before
subtracting $80\mathcal I$ is shifted by
$6(81\log s_h-\log s_b)$. Consequently
$$
 \left|\frac1{V_b}\log
       \frac{\int T_h\,d\mu_\beta}{\int T_b\,d\mu_\beta}
           -80(\mathcal I-6\log 2)\right|
       \le C\left(\beta^{-\kappa/3}+h^{-1}+b/N+b m\right).          \tag{5}
$$
For $h\to\infty$, $b m\to0$ in the stated window,
(4) in particular gives $Z_h/Z_b\ge\exp(40\mathcal I V_b)$
eventually. This positive increment concerns the normalization
after separating the declared contact. It is a free leading
term in the interacting integral. Neither (4) nor (5)
is a non-Gaussian physical interaction witness.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

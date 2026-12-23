# Conditional comparison after centering the log density

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and C18
at B08. Li Botao, human operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Target and base](wilson_subdivision_target_dec23.md).
All local blob identifiers refer to that input.

## 1. Uniform estimate on a single scale

Use [the orbit chart §§1–3](wilson_orbit_chart_dec22.md)
at **0d148564520c054f19ba347cf65b5c34299367ae** and
[the projected test §§1–4](wilson_orbit_dual_dec22.md)
at **4f2aa096909b21b01524c1dc18ef6414b4a3b558**.
Use the same fundamental chord $|1-U_f|$ of a plaquette, product
probability Haar, $S_W$ with $2|1-U_f|^2$ per face and weight
$W e^{-S_W/g^2}$. The exterior of a box is fixed. On its internal
links let $W>0$ have log variation at most $\epsilon^{-17/8}$ per
unit chord in the sum metric. Take
$$
   \epsilon=g^{1/6},\qquad
   \epsilon^{-2/3}\le L\le\epsilon^{-1},\qquad
   n=L^4,\qquad \rho=L^2,\qquad\delta=a/L .
$$
Here $L$ is any integer in this interval, and $a>0$ is the small
fixed chart constant. For each cube of $L$ sites per side strictly
inside the box, use the internal kinetic form $K_{\rm cube}$ equal
to half the sum of squared covariant increments, and retain only
interior rows of the massless Wilson matrix $D_0$. These are the
[November unitary shifts and kinetic form, lines 20–78](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L78)
with the adjoint hops of the projected test (1). Flat seam phases
can be removed on the cube. A smooth failure means that both
$$
 \begin{aligned}
   \sum_{\substack{f\\\mathrm{internal\ faces}}}|1-U_f|^2
       &\le\delta^2,\\
  \min_{\|v\|_2^2=n}
   \left(K_{\rm cube}(v)+L^2
              \sum_{\substack{x\\\mathrm{interior\ sites}}}|D_0v(x)|^2\right)
       &\le(\alpha_*-C_3/L)g^2 n
 \end{aligned}                                                       \tag{1}
$$
hold, with all adjoint spin components varied and $\alpha_*=2G_0+4I_W$
of [residual symbol §§1–2](wilson_residual_symbol_dec13.md).
For $j$ specified disjoint cubes of this size and fixed sufficiently
large $C_3$, uniformly in exterior links and the permitted $W$,
$$
          \boxed{\Pr\{\text{all }j\text{ are smooth failures}\}
                      \le \exp(-c j L^{1/3}).}                       \tag{2}
$$

## 2. Comparison on the curl plane

Average the weight and use the tilted orbit density of chart (2)
with $M=L^4(1+\log L)^2$. This step takes place on the entire
box before conditioning on the links incident to a cube.
The events (1) are invariant under the site rotations, and the
averaged multiplier retains the same log variation. The orbit
restriction $\mathcal L\le C_0 a$ costs at most a factor $2^j$,
including for cubes sharing exterior bonds, by chart §1.

On one cube use the conditional section, stationary point $X_*$,
inclusion $T$ from the transverse curl metric and action $S$ of
chart §§2–3. The affine variation vanishes on the boundary stencils
specified there. Equations (4)–(6) of that proof, through selection
of $X_*$, are independent of $g$ and the exterior multiplier.
If there is no chart completion satisfying the first line of (1),
the numerator vanishes. Otherwise put $X=X_*+gT\xi$ in the ball
of chart §2 and let $H=\nabla_c^2 S(X_*)$ in real curl coordinates.
We use
$$
 \tfrac34\,1\le H\le \tfrac54\,1,\qquad
 \|H-1\|_{\rm HS}\le C,\qquad
 \|\nabla_c^2 S(X)-H\|\le C L g\|\xi\|_2 .
$$
The dimension is at most $12L^4$. The core $\|\xi\|_2\le C' L^2$
lies inside this ball for every fixed $C'$ for small $g$ since
$g L^3\le\epsilon^3$. All smooth completions obeying the chart
condition lie inside the larger ball by chart §2.

Write $B(X)$ for the product of the smooth Haar Jacobian, the
averaged positive multiplier and the orbit factor on the cube.
All other factors are fixed on this section. Subtract its value
in logarithms at the stationary point, and put
$$
 J(\xi)=\log\frac{B(X)}{B(X_*)}
        -\frac{S(X)-S(X_*)}{g^2}+\frac12\langle\xi,H\xi\rangle .
$$
The log of $B$ has Lipschitz constant in $\xi$ at most
$C g[(1+\epsilon^{-17/8})L^3+ML]$ on the ball, by chart
(1),(3),(4), the bounded derivative of the exponential and
the square root of the number of links. For the last two terms
integrate the Hessian difference along the radius from $X_*$.
Their gradient has norm at most $C g L\|\xi\|_2^2$. Therefore
on the core
$$
 \operatorname{Lip}J\le
 C_{C'}g\left[(1+\epsilon^{-17/8})L^3+
                         L^5(1+\log L)^2\right]
 \le C_{C'}\left(\epsilon^{7/8}+\epsilon(1+|\log\epsilon|)^2\right).
                                                                    \tag{3}
$$
The constants are uniform in the smaller cubes. In particular
the bound tends to zero even though the bound for the absolute
oscillation from multiplying it by the core diameter can diverge.

## 3. Cancellation of the mean and the omitted tail

Extend $J$ by composing with Euclidean nearest-point projection
onto the core, and denote the result by $\widetilde J$. This extension
has the same Lipschitz bound and vanishes at the origin. Write
$\gamma_H$ for the centered Gaussian of precision $H$ and
$\bar J=\int\widetilde J\,d\gamma_H$. For every real $s$,
$$
  \int e^{s(\widetilde J-\bar J)}\,d\gamma_H
                 \le \exp(C s^2(\operatorname{Lip}J)^2).            \tag{4}
$$
Indeed compose with $H^{-1/2}$ and apply the rotation and Jensen
argument of projected test §3 to a unit Gaussian. Lipschitz
functions follow by smoothing and dominated convergence, using
linear growth. The bound on $H^{-1}$ gives
$|\bar J|\le C L^2\operatorname{Lip}J$.

Take $C'$ large enough that $\gamma_H(\mathrm{core})\ge1/2$
by its second moment. Applying Cauchy–Schwarz to the product of
the two opposite half exponentials on the core gives
$$
 \int_{\rm core} e^{J-\bar J}d\gamma_H
 \ge \frac{\gamma_H(\mathrm{core})^2}
          {\int e^{-(\widetilde J-\bar J)}d\gamma_H}\ge c>0 .
$$
For any event inside the core of unit Gaussian probability at most $p$,
the same integral over the event is at most $C p^{1/4}$. In fact
(4) at $s=2$ first pays its square root probability in $\gamma_H$.
The density of $\gamma_H$ relative to the unit Gaussian has bounded
second moment by the eigenvalue product after chart (6). Thus
the unknown exponential of the mean cancels in the ratio.

On the rest of the smooth numerator the log density relative to
the stationary point is at most
$-3\|\xi\|_2^2/8+C g[(1+\epsilon^{-17/8})L^3+ML]\|\xi\|_2$
by convexity. Outside the core this is at most $-\|\xi\|_2^2/4$.
Integrating half of this last exponent and retaining the other
half gives a ratio to the restricted denominator at most
$$
           C\exp(-C'^2 L^4/8+C L^4+|\bar J|)\le e^{-c L^4}.
$$
Here the Gaussian integral comparison constant in $C L^4$ is
independent of $C'$. Choose $C'$ first, then take $g$ small.
Consequently the conditional bound is $C p^{1/4}+e^{-c L^4}$.

## 4. Application of the stationary frame test

For clarity, the unit Gaussian input to this comparison is still
the one in projected test (3)–(6). All shell restrictions and
the $O(L^3)$ loss of the squared Gaussian norm in that calculation
use $\rho=L^2$ and $\delta=a/L$. The parameter-dependent steps
are as follows.

* The assumption of the second line of (1) bounds the internal
  kinetic energy by $\alpha_*g^2 L^4$. A path of at most $4L$
  bonds from a site of length at most one bounds the length of
  the trial field by $1+CgL^{5/2}\le2$. The two tree averages
  in projected test (4) have the same right sides. The selected
  stationary frame therefore has the bounds of its (5), including
  $\|\phi\|_2\le C L^3$ for the difference from a constant divided
  by $g$. No claim of small original link angles on all gauges
  enters this step.
* In its §4 the first nonlinear error paired with the dual row
  has bound $C L^3(1+g L^4)$, since on (3) of that test
  $\|A\|_\infty\le C L^2$ for the Gaussian link array $A$, and
  the weighted dual row has norm at most $C L^2$. The other two
  bounds are $C L^3$ and $C g L^4$. All three are bounded by
  $C' L^3$, uniformly since $g L^4\le\epsilon^2$.
* Thus the retained squared output divided by $g^2$ is at least
  $\alpha_* n-C' L^3$ simultaneously for all trials on the
  successful unit Gaussian set. Fix $C_3>C'$. The union of the
  Gaussian exceptions costs $p\le C e^{-c L^{1/3}}$ by projected
  test §3, including the root selection and the constant spinor net.

Apply §3 on the full conditional plane and integrate the frozen
coordinates. The estimate is uniform in the links off the cube.
Successive conditioning on the disjoint internal link sets and
the orbit factor $2^j$ of §2 now give (2). This estimate puts
no restriction on the actions of cubes where smoothness fails.
Their contribution is treated in [the subdivision](wilson_subdivision_form_dec23.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

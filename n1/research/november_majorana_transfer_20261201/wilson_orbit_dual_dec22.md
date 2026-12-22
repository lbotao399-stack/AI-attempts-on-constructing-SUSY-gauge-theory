# Testing all trial fields in fixed stationary frames

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08, D01 and D02. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **0f5e9b52f496bce4b2857d8d1adfb1f4e71025e3**.

## 1. The conditional event

Use [the orbit chart](wilson_orbit_chart_dec22.md) with
$\epsilon=g^{4/29}$, $L=\lceil\epsilon^{-1}\rceil$, $n=L^4$,
$\rho=\epsilon^{-2}$ and $\delta=a/L$. In the notation of
[moving cell §1](wilson_moving_cell_dec15.md), call a smooth cube
a smooth failure if some complex adjoint spin field $v$ on it has
$$
 \|v\|_2^2=n,\qquad
 \mathcal E(v)=
 \tfrac12\sum_{(x,\mu)\ {\rm internal\ edges}} |(T_\mu v)(x)-v(x)|^2
 +\rho\sum_{x\ {\rm interior\ sites}}|D_0v(x)|^2
 \le(\alpha_*-C_3/L) g^2 n .                                      \tag{1}
$$
Here $T_\mu$ is adjoint forward transport and $D_0$ the massless
Wilson operator. Scalar unit seam phases are removable on each
contractible cube. The test is invariant under the full site orbit.
The identity for the first term comes from the November
[WilsonFrame kinetic form](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L78)
since adjoint shifts are unitary and commute with spin.
The unweighted Dirac row uses the same $1+H_0$ as in
[the first estimate §2](../chiral_flow_20261216/wilson/README.md).

For a large enough fixed $C_3$ the original conditional probability
of smooth failure on any $j$ specified disjoint cubes strictly inside
the box satisfies
$$
                       \Pr\le \exp(-c j L^{1/3}).                    \tag{2}
$$
By chart (7) it suffices to prove an exceptional probability
$\le\exp(-c L^{1/3})$ in the unit Gaussian on one conditional plane.
Write $X=X_*+g A$ there, $A=T\xi$ for the ordinary link array
of the standard real Gaussian in curl coordinates. Use the core
$\|\xi\|_2\le C' L^2$. All choices below except the trial field and
the final selection among roots are fixed by the conditioning.

## 2. Frame alignment

For each root $r$ let $K_r(X,x)$ be the fundamental product taking
the value at $x$ to the root along the ordered axial tree of
[tree roots §2](wilson_tree_roots_dec16.md). Use its adjoint action
on fields. With probability at least $1-e^{-c L^2}$,
$$
                         \|A\|_2\le C L^2 .                          \tag{3}
$$
Indeed $\|T\|^2\le C L^2$ and $\|T\|_{\rm HS}^2\le C L^4$ by
chart (4). For squared singular values $\lambda_i$ and independent
unit normals $z_i$, the logarithm of the moment generating function
of the sum of $\lambda_i z_i^2$ at $s=c_0/L^2$ is at most
$2s\sum_{i\ {\rm singular\ values}}\lambda_i$ for sufficiently small
$c_0$, by $2s\lambda_i\le1/2$. This proves (3).

For a fixed directed edge in axis $i$, a path from $r$ to $x$ using
that edge prescribes all lower coordinates of $x$ and all higher
coordinates of $r$. The average over roots of the number of such
destinations is at most $L$ by cancellation of the $L^{4-i}$
higher destination choices against the root probabilities.
Each path has at most $4L$ steps. Telescoping and Cauchy–Schwarz
therefore give, with $\mathbb E_r$ uniform over roots,
$$
 \begin{aligned}
 \mathbb E_r\sum_{x\ {\rm sites}}
   |\operatorname{Ad}K_r(X,x)v(x)-v(r)|^2
       &\le 8L^2\mathcal E(v),\\
 \mathbb E_r\sum_{x\ {\rm sites}}
   |K_r(X,x)-K_r(X_*,x)|^2
       &\le C L^2 g^2\|A\|_2^2 .
 \end{aligned}                                                     \tag{4}
$$
The second line uses the bounded derivative of the exponential and
telescopes ordered products of unitaries. The stationary plaquette
array has norm at most $C\delta$ by chart §2. Thus by the face
multiplicity estimate of tree roots §2, for
$$
 U_e^*=K_r(X_*,x) U_e(X_*)K_r(X_*,y)^{-1},\quad D_e=|1-U_e^*|
$$
on internal edges from $x$ to $y$, the mean of $\|D\|_2^2$ is
at most $C L^2\delta^2$, and $\|D\|_\infty\le C\sqrt L\delta$
for every root. Taking four times each of the three mean bounds
gives a common root. The pointwise length of $v$ is at most
$1+CgL^{5/2}\le2$, by a path from a site of length at most one
and (1). By (3)–(4) the stationary-frame field is thus within
$CgL^3$ in counting norm of the constant $v(r)$. Its normalization
puts $|v(r)|$ within $CgL$ of one.

For each root with $\|D\|_2\le C L\delta$, the array
$K_r(X_*,\cdot)$ has ordinary neighboring differences of norm at
most $C(\|D\|_2+\|X_*\|_2)\le C a$ in counting norm. Indeed multiply
the defining edge relation by the unitaries on either side.
The scalar box Poincaré inequality on its four real components
gives norm at most $C L a$ from the mean. Some site value has
squared distance from the mean no larger than the average squared
distance. Multiply all its frames on the left by the inverse of
this site value, choosing the site by a fixed tie rule, and denote
the resulting frame by $K_x$. This simultaneous rotation preserves
$D_e$. In this frame the selected root satisfies
$$
 \begin{aligned}
 \|K-1\|_2&\le C L a,\qquad
 \|D\|_2\le C a,\qquad \|D\|_\infty\le C L^{-1/2},\\
 \operatorname{Ad}K_x v(x)&=w+g\phi(x),\qquad
                       |w|=1,\quad \|\phi\|_2\le C L^3 .            \tag{5}
 \end{aligned}
$$
For $w$ use the normalized, equally rotated root value. All the
frames used for subsequent Gaussian tests depend only on $X_*$
and the candidate root. They are held fixed in differentiation.

## 3. Simultaneous Gaussian outputs

On the auxiliary periodic cube let $B$ be the flat paired output of
[residual symbol (1)–(4)](wilson_residual_symbol_dec13.md) with edge
factor $1/\sqrt2$ and Dirac factor $\sqrt\rho$. For constant $w$ let
$H_w A$ be $\dot B(A)w$ orthogonally projected off the range of $B$,
where the dot differentiates the links at zero. Write $R_0$ for
retention of the rows in (1), padding the other rows by zeros, and
$B_*$ for the retained stationary operator in the fixed frame (5).
Choose the twelve drift vectors $B_* w$ for the twelve complex
basis values of $w$. Use the following restrictions on each dyadic
shell $j$ of the real transverse mean-zero curl space.

* Impose the input zeros of chart §2. Wraps or edges touching a
  noninternal face lie on finitely many coordinate planes. A Fourier
  shell restricted to one plane has at most $C j^3$ real dimensions
  since the remaining three coordinate frequencies are bounded by
  $2j$. No path constraint is imposed on the varied angles.
* Require $H_w A$ to vanish on every discarded row and to be
  orthogonal to the drift vectors, simultaneously for all twelve
  basis values. These cost at most $C j^3$ more dimensions since
  $H_w$ preserves frequencies and discarded rows lie on boundary
  planes. Constants are absent automatically.

Take the union of curl-orthonormal real bases of these simultaneous
kernels, and complete it in the input subspace of chart §2.
Decompose $A=A_1+A_2$ into the first and remaining directions.
For $Y=H_w A_1$ write $Y_e,Y_D$ for its edge and already weighted
Dirac rows, and $\mathcal Y=(Y_e,\sqrt\rho\,Y_D)$.
The same statements hold for complex unit $w$ by linearity.

Here are the estimates needed, simultaneous for all unit $w$ on
the core, apart from probability at most $e^{-cL^{1/3}}$.
In the last estimate allow every bounded stencil displacement
matching rows to incident links, with bounded multiplicity.
$$
 \begin{aligned}
 \|H_w A\|_2^2&\ge\alpha_* n-C L^3,\qquad
                     \|H_w A_2\|_2^2\le C L^3,\\
 \|\mathcal Y\|_4+\|A\|_4&\le C L,\qquad
                           \|D\mathcal Y\|_2\le C .                  \tag{6}
 \end{aligned}
$$

For the first line the unrestricted shell norm of $H_w$ is
$\le CL/j$, and the unrestricted squared Hilbert–Schmidt norm is
at least $\alpha_* n-C L^3$ by
[moving cell §2](wilson_moving_cell_dec15.md). This uses the
$C/\rho$ penalty error and $C/L$ Riemann error for the integrand
$2/\hat q^2+4/F(q)$ of residual symbol. Completing the simultaneous
kernels shell by shell loses at most
$$
                C\sum_{j\ {\rm dyadic\ shells}} j^3(L/j)^2
                           \le C L^3 .
$$
This bounds the loss for the full input restriction and the mean
squared norm on its remaining $A_2$ directions, by extending any
orthonormal set in the orthogonal complement. The upper tail follows
as in (3) with threshold $C L^3$, hence probability $e^{-c L}$.
For $H_w A$, the sum of squared eigenvalues of its Gaussian covariance
is at most $C L^4\log(2L)$ by $C j^4$ shell dimensions and the
operator norm bound, since restriction only decreases singular values.
For the lower tail use
$\log\mathbb E\exp(s\lambda(1-z^2))\le s^2\lambda^2$
for $s,\lambda\ge0$ and a real unit normal $z$. A deviation $L^3$
costs $\exp(-cL^2/\log(2L))$. The core gives operator norm at most
$C L^3$ from $w$ to $H_w A$ at fixed $\xi$. A Euclidean
$L^{-4}$ net of at most $(1+2L^4)^{24}$ points on the unit sphere
thus costs at most $C L^2$ in squared-norm interpolation. For upper
bounds it suffices to use the twelve basis values and Cauchy–Schwarz.

For the second line, the unrestricted maps to $A$ and to the two
parts of $\mathcal Y$ before input restriction all have shell norm
at most $CL/j$. For the extra Dirac weight this follows directly
from residual symbol (3), which gives the multiplier
$\rho W(q)/(W(q)+\rho F(q))\le1/2$ on the unweighted Dirac
derivative, with $W(q)=\hat q^2/2$. Consequently each scalar row
has variance at most $C$ by the shell calculation of chart (4).
The fourth moments give mean fourth norm at most $C L$. A shell
output $y$ has $\|y\|_\infty\le C(j/L)^2\|y\|_2$, hence
$\|y\|_4\le C(j/L)\|y\|_2$. Summing by Cauchy–Schwarz gives
Lipschitz constant $C\sqrt{\log(2L)}$ for these fourth norms
in standard Gaussian coordinates, since every input projection
has curl norm at most one. The mean of $\|D\mathcal Y\|_2$ is
at most $C\|D\|_2\le C$ by the row variances. Its Lipschitz
constant is at most
$$
 C\|D\|_4\sqrt{\log(2L)}
 \le C \|D\|_\infty^{1/2}\|D\|_2^{1/2}\sqrt{\log(2L)}
 \le C L^{-1/4}\sqrt{\log(2L)} .
$$

For clarity, a real Lipschitz function of a unit Gaussian with
constant $l$ has upper tail at deviation $u$ at most
$\exp(-2u^2/(\pi^2 l^2))$. Subtract its value on an independent
copy inside the exponential by Jensen. Integrate its derivative
along the rotation from the copy to the original through angle
$\pi/2$, and use Jensen again with uniform angle. The velocity
is an independent standard Gaussian at every angle, giving log
moment at parameter $s$ at most $\pi^2s^2 l^2/8$. Smooth
approximation preserves the constant. Applying this at deviations
$L$ and one proves the second line of (6), even after union over
the at most $L^4$ candidate roots, basis values and stencil choices.

## 4. Actual nonlinear pairing

In the selected frame let $Z$ be the paired output on the field
in (5), divided by $g$, with zero padding. It equals
$$
      B_*w/g+ R_0 B\phi+R_0\dot B(A)w+(u,\sqrt\rho\,v_1).
$$
The absolute pairing of the final error with $Y$ is at most
$C L^3$. To see this pair the unweighted errors with $\mathcal Y$,
for which $\|\mathcal Y\|_2\le C L^2$ by (6).

1. Replacing the actual operator on $\phi$ by the flat one costs
   at most
   $C\|\phi\|_2(\|D\mathcal Y\|_2+
                 g\|A\|_\infty\|\mathcal Y\|_2)\le C L^3$,
   summed over finitely many stencil types. The rotated actual
   link differs from identity by at most $D_e+Cg|A_e|$.
2. The derivative on $w$ at $X_*$ in this fixed frame differs from
   the flat derivative by coefficients bounded on each edge by
   $C(|K_x-1|+|K_y-1|+|X_{*,e}|)$, also for inverse links. Indeed
   differentiate $K_x U_e(X)K_y^{-1}$ and its adjoint action and
   use bounded second derivatives of the exponential. The coefficient
   norm is $\le C L$ by (5) and chart §2. Hölder with exponents
   $2,4,4$ bounds this pairing by $C L\|A\|_4\|\mathcal Y\|_4
   \le C L^3$.
3. The second-order Taylor remainder on $w$ after division by $g$
   costs at most $C g\|A\|_4^2\|\mathcal Y\|_2\le CgL^4$.

The first two principal terms pair to zero by construction and
the third pairs exactly as $H_w A$. Therefore
$$
 \begin{aligned}
 \mathcal E(v)/g^2=\|Z\|_2^2
 &\ge 2\operatorname{Re}\langle Y,Z\rangle-\|Y\|_2^2\\
 &\ge \|H_w A\|_2^2-\|H_w A_2\|_2^2-C L^3
 \ge \alpha_* n-C' L^3 .
 \end{aligned}
$$
This contradicts (1) for $C_3>C'$. No independence between the
trial field and the derivative is assumed. Equations (3) and (6)
and chart (7) prove (2).

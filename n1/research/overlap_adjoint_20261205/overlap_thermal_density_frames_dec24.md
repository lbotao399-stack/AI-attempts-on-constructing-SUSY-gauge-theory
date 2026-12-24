# Short gradients and single-link derivatives of the clamped frame

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the thermal law](overlap_thermal_density_target_dec24.md)
at **6b3bdaedc09a06827f33189e2ef3db3a78ac1865**.
Earlier inputs refer to the main there. As in
[local quadratic §§2–3](overlap_local_quadratic_dec19.md),
$H$ in this calculation denotes the number of **sites** per
axis of a cube $Q$. Use $d$ for the ordinary forward gradient,
$B$ for the linear curl, $\Delta$ for the positive scalar
Laplacian on the periodic grid, acting componentwise. In the
Euclidean counting products, $B^*B=\Delta-dd^*$ on links
and $d^*d=\Delta$ on sites. Lie generators are the original
$-{\rm i}\sigma_j$ for the three Pauli matrices.

## 1. Interior derivatives

Use powers of three $H$ with
$\beta^{6/25}/3\le H\le\beta^{2/5}$ and put
$q=\ell^{10}/\sqrt\beta$. Suppose every internal fundamental
rectangle $I$ with longer side $L_I$ satisfies
$$
                    |1-U_I|<3q\sqrt{L_I}.
$$
Use the **local** clamped frame $g_z$ of
[path frames §§2–3](overlap_path_frames_dec20.md).
On internal directed bonds $f=(z,z')$ put
$X_f=\log(g_z^{-1}U_f g_{z'})$, extended by zero on other
bonds. The principal logarithm exists for large $\beta$.
For any internal straight segment of length $k$,
$$
 \|X\|_\infty\le Cq,\qquad
 \left|\sum_{f\ {\rm segment\ bonds}}X_f\right|
                \le C(q\sqrt k+k\ell q^2)\le C' q\sqrt k .          \tag{1}
$$
Indeed the local proof there uses only sorting of clamped
prefixes, first meetings and binary subdivision, with
$\sqrt{\ell/\beta}$ replaced here by $3q$. The chord of
each framed segment is at most $Cq\sqrt k$. The averaged
product has modulus at least $3/4$ since $q\sqrt H\to0$.
The last inequality uses $\ell q\sqrt H\to0$.

Test a positive link $e=(x,y)$ at distance at least $c_0H$
from the walls, $c_0>0$ fixed. At this point vary just that
link by left multiplication with velocity $g_x v g_x^{-1}$,
keeping this axis fixed during differentiation, for unit
imaginary quaternion $v$. For the derivative
$\Omega_z=g_z^{-1}\dot g_z$ there are **real scalars**
$c_z$ independent of $v$ with
$$
 \begin{aligned}
 |c_z|+\|\Omega_z\|&\le C(1+\operatorname{dist}(z,x))^{-3},\\
 \|\Omega_z-c_z v\|&\le
              Cq\sqrt H (1+\operatorname{dist}(z,x))^{-3}.         \tag{2}
 \end{aligned}
$$
In particular the corresponding two counting two-norms are
at most $C$ and $Cq\sqrt H$ in four dimensions.

Here is the use probability in (2). Use lower anchors at
dyadic sides $s$ from one to the least dyadic side at least
$H$, clamped to the cube. At side $s$ the coordinate runs
go to the next anchor at $2s$. For a fixed run to use $e$,
each of its three transverse coordinates must be the specified
**interior** coordinate, hence cannot arise from clamping.
It is the anchor at $s$ or at $2s$ and this event costs
at most $1/s$ per transverse coordinate. The offsets in
different axes are independent. The final run group to the
fixed corner obeys the same bound, since a transverse
coordinate already moved to the corner cannot hit the link.
Every such run lies within distance $Cs$ of $z$. Thus the
expected number of uses is bounded by
$$
 C\sum_{\substack{s\ {\rm dyadic\ sides}\\
                  Cs\ge\operatorname{dist}(z,x)-1}}s^{-3}
            \le C'(1+\operatorname{dist}(z,x))^{-3}.
$$
To compute the color error, first freeze all the frames at
the point of evaluation. In these frozen axes each path
prefix and suffix differs from identity by at most
$C q\sqrt H$, since the sum of the square roots of its
dyadic run lengths is at most $C\sqrt H$. The corner frame
itself is one. Each insertion in the product is consequently
$\pm v$ up to $Cq\sqrt H$, including the inverse hop.
Average and differentiate radial projection in these frozen
axes. At a positive real argument its differential on imaginary
quaternions is real scalar multiplication, and the norm of
the reciprocal radius is bounded. This proves (2).

As maps of $v$ the derivatives of the internal logarithms
satisfy
$$
 \dot X_f=\mathbf1_{\{f=e\}}v+\Omega_{z'}-\Omega_z+\mathcal R_f,
 \qquad
 |\mathcal R_f|\le Cq\big(\mathbf1_{\{f=e\}}+
                                      |\Omega_z|+|\Omega_{z'}|\big).
                                                                    \tag{3}
$$
This follows by differentiating the framed product and the
logarithm at a chord at most $Cq$ from one. Extend all arrays
by zero, restricting the right hand side of (3) to internal
links. Thus $\dot X$ has counting two-norm at most $C$ and
differs from a scalar array times $v$ by at most $Cq\sqrt H$
in that norm, uniformly in $v$. This last statement also holds
in the maximum norm.

## 2. A finite sequence of multipliers

Take $r$ the largest dyadic integer at most $\beta^{1/5}$.
On the periodic grid let $\psi_h$ have symbol $\psi(hp)$
for dyadic $2\le h\le r$, with $\psi$ real, even, smooth,
equal to one on $|p|\le1/2$ and zero on $|p|\ge1$ in the
principal momentum cube. Take $\psi_1=1$ as an operator.
Put
$$
 G_h=(1-\psi_h)\Delta^{-1},\qquad
 K_h=G_{2h}-G_h\quad(1\le h<r,\ h\ {\rm dyadic}).
$$
The inverse is zero on constants. For every fixed $k$ and
each order $j=0,1,2$ of unit lattice differences,
$$
 \begin{aligned}
 |\nabla^j K_h(z)|&\le C_k h^{-2-j}(1+\operatorname{dist}(z,0)/h)^{-k},\\
 |\nabla^j\psi_h(z)|&\le C_k h^{-4-j}(1+\operatorname{dist}(z,0)/h)^{-k}.
 \end{aligned}                                                       \tag{4}
$$
Here the argument $z$ denotes the convolution kernel.
The shell for $K_h$ is supported between radii $1/(4h)$
and $1/h$ for $h\ge2$. Its symbol after $j$ differences
has momentum derivatives of order $l$ bounded by $C_l h^{2-j+l}$
on this support, by the symbol of $\Delta$. At $h=1$ it is
smooth on the entire periodic cube and zero near zero. The
count $C V/h^4$ and summation by parts as in local quadratic
§3 give (4), with the same proof on the ball for $\psi_h$.
In particular the counting one- and two-norms of $K_h$ are
at most $Ch^2$ and $C$, respectively. Kernels in (4) have
arbitrarily small polynomial tails in $\beta$ beyond any
fixed positive fraction of $H$, since $H/r\ge\beta^{1/25}/3$.
The same holds for the finite sums below.

For use on $X$, any kernel bounded as in the second line
of (4) through first differences maps $X$ to a field of
maximum norm at most $C q/\sqrt h$. To see this fix an
input direction and partition its internal lines into
intervals of at most $h$ bonds. On each interval sum by
parts using (1) on every prefix. This costs $Cq\sqrt h$
times the supremum of the kernel plus $h$ times the
supremum of its first difference, with the same factor.
For any output point the number of intervals within
distance $R h$ is at most $C(1+R)^4 h^3$ using full
intervals except at the ends. Summing the decaying
bound over dyadic $R\ge1$ gives $Cq/\sqrt h$.
Restricting a segment to the cube or translating across
the periodic seam does not increase the bound beyond
a fixed multiple. This argument applies to
$K_h B^*B$ as well, since (4) also holds with $j=3$ by
the identical difference proof.

## 3. Changing the frame only through $r$

Put $Y=G_r d^* X$ and $g'_z=g_z\exp(-Y_z)$ in $Q$.
Use the internal logarithms $X'$ in this second frame.
Define link arrays on the periodic grid by
$$
 X^{(h)}=(G_r-G_h) B^*B X+\psi_r X,\qquad h=1,2,4,\ldots,r .
$$
These arrays are linear in the original logarithms. Then
$$
 \boxed{\begin{aligned}
 X^{(1)}&=X-dY,\qquad X^{(h)}-X^{(2h)}=K_h B^*B X,\qquad X^{(r)}=\psi_r X,\\
 \|X^{(h)}\|_\infty&\le Cq/\sqrt h,\qquad
 \|Y\|_\infty\le C r q,\qquad
 \|X'-X^{(1)}\|_{\infty,{\rm internal}}\le C r q^2 .
 \end{aligned}}                                                       \tag{5}
$$
Indeed $G_r\Delta=1-\psi_r$ including the constant.
Sum the bounds of §2 on dyadic scales at or above $h$.
The one-norm of $G_r d^*$ is at most $Cr$ by (4).
Thus $\|dY\|_\infty\le C q$. For the final bound expand
$\log(\exp Y_z\exp X_f\exp(-Y_{z'}))$ in
$X_f,Y_{z'}-Y_z$ at fixed $Y_z$. The constant is zero
and the linear coefficients differ from those at $Y_z=0$
by at most $C|Y_z|$, by smoothness on a fixed small ball.
The remaining quadratic error is at most $Cq^2$.

For the same interior test as in (2), now taken in the
$g'_x$ axes, the moving frame
$\Omega'_z=(g'_z)^{-1}\dot g'_z$ satisfies
$$
 \boxed{\displaystyle
  \sup_{z\in Q}|\Omega'_z|\le C,\qquad
  \sup_{z\in Q}|\Omega'_z-c'_z v|
                   \le C q(\sqrt H+r)}                              \tag{6}
$$
for some real $c'_z$ independent of $v$. In fact the change
of input axes is a rotation within $Crq$ of identity.
For $\dot Y=G_r d^*\dot X$, the kernel of $G_r d^*$ has
bounded counting two-norm by (4), summing $C/h$ over
dyadic scales. Apply (3) and counting Cauchy–Schwarz to
$\dot X$ and to its difference from the scalar array.
Differentiating $g_z\exp(-Y_z)$ now proves (6) by smoothness
of the exponential and $\|Y\|_\infty\le Crq$. This avoids
a factor $H$ in the non-scalar part of the derivative.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

# Two sharpness tests for the harmonic pencil

Use the notation of [the theorem](proof.md). All parameters in these
examples are real and positive. For a matrix with diagonal $q,q$,
upper right $b\in\mathbb R$ and lower left $c(q)\in\mathbb H$, the right
column $(b,-q)$ maps to $(0,-(q^2-bc(q)))$. Its norm is at least $b$,
so

$$
 |q^2-bc(q)|\le b\eta\quad\Longrightarrow\quad s_1(Q(q))\le\eta .
 \tag{1}
$$

## 1. Small second derivatives still allow a singular hypersurface

Write $q=t+v$ with $t$ real, $v$ pure imaginary, $s=|v|^2$.
For $0<\alpha\le1/16$ choose

$$
 b=\alpha/4,\qquad \lambda=\alpha^2/16,\qquad R=\alpha b\lambda .
$$

Take a fixed smooth function $0\le\chi\le1$ equal to one on the closed
unit ball and zero outside the ball of radius two. Use

$$
 E(q)=\begin{pmatrix}0&b\\c(q)&0\end{pmatrix},\qquad
 c(q)=-\lambda t/b+\frac{2}{b\lambda}\chi(q/R)(s-t^2)v .
$$

The norm of $E$ is $\max(b,|c|)$. On $B_1$ the linear term and its
first derivative are bounded by $\lambda/b=\alpha/4$. For $j=0,1,2$
the $j$-th derivative of the cutoff cubic is bounded by
$C_\chi R^{3-j}/(b\lambda)$, by writing it as a fixed smooth compactly
supported function of $q/R$ times $2R^3/(b\lambda)$. Thus for all
sufficiently small $\alpha$ we have $\|E\|_\infty\le\alpha$ and
$\|DE\|_\infty+\|D^2E\|_\infty=O_\chi(\alpha)$. In particular the
first theorem applies, even for arbitrarily small derivative tolerances.
Each example is smooth. The scaled third derivatives grow as
$\alpha^2/(b\lambda)$ already at zero.

Inside $|q|\le R$, expand $q^2=t^2-s+2tv$ to obtain the exact factorisation

$$
 q^2-bc(q)=(t^2-s+\lambda t)(1+2v/\lambda). \tag{2}
$$

For $|v|\le R/4$ put $t_0=(\sqrt{\lambda^2+4s}-\lambda)/2$.
It solves $t_0^2+\lambda t_0=s$, with $0\le t_0\le s/\lambda\le R/16$
since $R\le\lambda$. This gives a smooth three-dimensional sheet of
singular matrices. For every $0<\eta\le\lambda R/b$ use the tube

$$
 |v|\le R/4,\qquad |t-t_0|\le b\eta/(4\lambda)\le R/4 .
$$

It lies inside $|q|\le R$ by the triangle inequality.
There $|t+t_0+\lambda|\le2\lambda$ and $|1+2v/\lambda|\le2$.
Factor the real part of (2) as $(t-t_0)(t+t_0+\lambda)$ and apply (1).
The tube lies in the sublevel, so by integration over $v$

$$
 V(\eta)\ \ge\ \frac{4\pi}{3}(R/4)^3\,\frac{b\eta}{2\lambda}.
$$

For one fixed sufficiently small $\alpha$, every exponent greater than
one fails as $\eta\downarrow0$. Even along $\alpha\downarrow0$, the ratio
to $\eta^2(\alpha+\eta)^2$ diverges for $\eta=o(\alpha^9)$, since
$R=\alpha^4/64$. The existence of the root and the singular-value implication on the
entire tube are checked by [`tube`](HarmonicPencil.lean).

## 2. A constant example saturates the three-derivative bound

Keep $b=\alpha/4$ and set $c=-b$. All positive-order derivatives of $E$
vanish. On $0<\eta\le b$ take

$$
 |t|\le\eta/8,\qquad \big||v|-b\big|\le\eta/8 .
$$

Then $q_*=bv/|v|$ is pure imaginary, $q_*^2=-b^2$,
$|q-q_*|\le\eta/4$ and $|q|+|q_*|\le3b$. Use
$q^2-q_*^2=q(q-q_*)+(q-q_*)q_*$ and (1). The entire displayed set
lies in the sublevel and has volume at least $c_0 b^2\eta^2$ by the
three-dimensional spherical shell formula. This gives the opposite
inequality up to constants in the small-$\eta$ regime of part 2.

Both examples concern the finite class of matrix-valued functions in
the theorem. No gauge links generating either prescribed perturbation
are asserted.

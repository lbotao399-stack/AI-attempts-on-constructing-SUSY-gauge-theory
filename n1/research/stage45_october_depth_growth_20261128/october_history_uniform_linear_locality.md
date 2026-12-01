# Uniform locality of the effective October gauge quadratic at identity

Use the linearization at the coherent identity field of the actual centered
ratio-three October gauge history. Factor out the common \(g^{-2}\).
Let the fine Wilson coefficient and every gauge penalty coefficient be
in fixed compact positive intervals. Denote by \(H_k\) the minimized
quadratic classical energy on level \(k\) links, with all earlier
levels retained in the minimization and terminal links prescribed.
Constants below are uniform in finite periods and in \(k\).

The complete \(H_k\) has an exponentially summable kernel in its own
level \(k\) cell units with uniform constants. The one-step precision
\(L_j=H_j+c_jQ_j^\dagger Q_j\) restricted to the usual centered rooted
forest also has a uniform gap and a uniformly exponentially summable
inverse and inverse square root. This supplies a local Gaussian
reference for the linearized history in one-level coordinates.

## Exact fictitious covariance on full link fields

The actual linear predictor satisfies \(Q_j=\overline T_j-d_{j+1}h_j\),
where the averaged thin map \(\overline T_j\) is a scalar convolution
followed by oriented thin summation by three; see the
[linear predictor calculation](october_history_relative_mismatch.md).
The convolution weights are nonnegative, finite range and uniform
modulo three in each phase of the vector residue. In particular
\(\|\overline T_j\|_{2\to2}\le 1/3\), and it maps gradients to
gradients exactly. Index a positive link by its origin.
On the space of fields modulo gradients the \(Q_j\) and
\(\overline T_j\) maps agree.

In a nonzero Fourier fiber the bare covariance on the quotient is
\(b_0^{-1}/\widehat q^2\) times the transverse identity. It is the
projection of the full, fictitious covariance
\(b_0^{-1}(\widehat q^2)^{-1}I_4\). Each exact original pin contributes
\(c_j^{-1}\) times the transverse identity to covariance on the
quotient. To check that no longitudinal cost modifies this assertion,
for given transverse fields and residuals choose the fine
longitudinal pieces in descending scale order. Prediction covariance
maps a gradient to the gradient of its potential at the retained
roots. The restriction of site potentials to those roots is
surjective, so each longitudinal residual can be set to zero,
with the prescribed terminal representative held fixed. Rooted
forest gauge changes preserve every residual. The quotient
Gaussian covariance is therefore the result of passing the
fictitious full covariance through the \(\overline T_j\) maps and
adding full fictitious independent noise \(c_j^{-1}I_4\) at each step,
then compressing onto the gradients' orthogonal complement.
Gradients in the fictitious product remain gradients, so this
compression recovers the complete actual minimized energy.

Use \(d_\mu(q)=e^{iq_\mu}-1\) and
\(\widehat q^2=\sum_\mu d_\mu(q)d_\mu(-q)\).
The full fictitious covariance is diagonal in the four link
directions, since each averaged thin map preserves its link
direction. Colors are identical. On a depth-ratio \(L=3^k\) the
linear map from the fine lattice to level \(k\) has symbol
\[
 B_{L,\mu}(q)
  = W_L(q)\frac{d_\mu(Lq)}{d_\mu(q)},\qquad
 W_L(q)=\prod_{j=0}^{k-1} w(3^j q).
 \tag{1}
\]
The apparent singularity in the thin quotient is removable by the
sum of the \(L\) oriented consecutive links. Here \(w\) is the
finite-range Fourier multiplier of the positive averaging kernel.
Each factor in (1) is the actual one-step average followed by its
thin path. Intermediate thin factors telescope because \(w\) is
orientation independent. The accumulated maps starting at later
levels are given by the same formula with their shorter ratio.

## Alias estimates in complex coarse momentum

For \(p\) a level-\(k\) momentum, the fine aliases are
\(q_n=(p+2\pi n)/L\), \(n\in(\mathbb Z/L)^4\). The bare contribution
to diagonal entry \(D_\mu(p)\) of the fictitious final covariance is
\[
 \frac{b_0^{-1}}{L^4}\sum_n
       \frac{B_{L,\mu}(q_n)B_{L,\mu}(-q_n)}{\widehat q_n^2}.
 \tag{2}
\]
The analogous pin term from a shorter ratio \(L'\) has the same
alias numerator and no denominator, multiplied by \(c_j^{-1}\).
The last pin contributes \(c_{k-1}^{-1}I_4\) exactly.

The normalized alias square sum has a uniform complex bound:
\[
 L^{-4}\sum_n |B_{L,\mu}(q_n)|^2\le e^{C|\operatorname{Im}p|}L^{-2}.
 \tag{3}
\]
Indeed the actual positive link averaging in (1) has coefficients
\(b_u\ge0\) with support \(|u|\le C L\) in fine units. Parseval on the
finite residue group writes the left side as
\(\sum_{r\bmod L}|\sum_{u\equiv r}b_u e^{ip\cdot u/L}|^2\).
Taking absolute values inside the sum bounds it by
\(e^{C|\operatorname{Im}p|}\sum_r(\sum_{u\equiv r}b_u)^2\).
This last sum is the real alias square sum at \(p=0\), which is at most
\(L^{-2}\) by composing the actual one-step norm bound.
Cauchy–Schwarz gives the analogous sum of the absolute products
\(B(q_n)B(-q_n)\). Thus the sum of the entire analytic pin series is
uniformly bounded on every fixed sufficiently small strip, since
\(\sum_{j\ge0}3^{-2j}<\infty\).

Near \(p=0\) the high aliases \(n\ne0\) in (2) have real centered
momentum norms at least \(c/L\). Therefore
\(\operatorname{Re}\widehat q_n^2\ge c'/L^2\) for sufficiently small
complex \(p\); the error in the real part from imaginary momentum is
\(O(|\operatorname{Im}p|^2/L^2)\).
Use (3) to bound the entire high-alias sum uniformly. The same proof
treats all aliases over a fixed real region away from zero, with a
uniform smaller complex neighborhood. On the small complex neighborhood
of zero set
\[
 s_L(p)=L^2\widehat{p/L}^{\,2},\quad
 w_{L,*}(p)=W_L(p/L)W_L(-p/L),\quad
 a_\mu(p)=b_0^{-1} w_{L,*}(p)
   \frac{d_\mu(p)d_\mu(-p)}{L^2 d_\mu(p/L)d_\mu(-p/L)}.
\]
Then (2) and the pin terms give the exact meromorphic expression
\(D_\mu=a_\mu/s_L+b_\mu\), where \(b_\mu\) is holomorphic and uniformly
bounded on that neighborhood. Each \(a_\mu\) is holomorphic and
bounded away from zero on a smaller fixed neighborhood. For the
product \(W_L\), the one-step bound \(w(z)=1+O(|z|)\) and
\(\sum_{j<k}3^j/L<1\) give \(W_L(p/L)=1+O(|p|)\) uniformly.
The removable thin ratios are \(1+O(|p|^2)\) there.

## Cancellation in the gauge-invariant precision

For real \(p\ne0\), invert the compression of the full diagonal
covariance \(D\) to \(d(p)^\perp\) and extend by zero on the gradient.
Equivalently, minimize the \(D^{-1}\) norm over the gradient
representative of a fixed transverse vector. The full matrix of the
result is
\[
 H_k=D^{-1}-D^{-1}d(p)
       [d(-p)^T D^{-1}d(p)]^{-1} d(-p)^T D^{-1}.
 \tag{4}
\]
The potentially singular second denominator cancels at small complex
momenta. Let \(A_\mu=a_\mu+s_L b_\mu\) and
\[
 C_*(p)=\frac{b_0}{w_{L,*}(p)}
       -\sum_\mu \frac{d_\mu(p)d_\mu(-p)b_\mu(p)}{a_\mu(p)A_\mu(p)} .
\]
The thin factor in \(a_\mu\) gives the exact identity
\(\sum_\mu d_\mu(p)d_\mu(-p)/a_\mu=s_L b_0/w_{L,*}\).
Subtracting the \(A_\mu\) formula from it yields
\(d(-p)^T D^{-1}d(p)=s_L^2 C_*(p)\).
Thus (4) extends through the complex zero set of \(s_L\) as
\[
 (H_k)_{\mu\nu}
   = \frac{s_L\delta_{\mu\nu}}{A_\mu}
     -\frac{d_\mu(p)d_\nu(-p)}{A_\mu A_\nu C_*(p)} .
 \tag{5}
\]
Both \(A_\mu\) and \(C_*\) are bounded away from zero uniformly
near zero since \(A_\mu(0)=b_0^{-1}\), \(C_*(0)=b_0\), and the bounds
on the analytic terms are uniform on a fixed neighborhood.
At \(p=0\) the minimized energy vanishes on all terminal constant
angles, since coherent constant fine angles scaled by \(1/3\) at each
preceding step have zero Wilson and pin costs. Equation (5) gives
precisely the same value there.

Away from \(p=0\), (2) is holomorphic and uniformly bounded in a
fixed complex neighborhood of each real momentum. Each real \(D_\mu\)
has the uniform positive lower bound from the last gauge pin.
The real denominator in (4) is bounded away from zero on any fixed
region separated from zero since \(\widehat p^2\) is, and \(D_\mu\)
are uniformly bounded above there. Cauchy bounds preserve both
margins on a common smaller complex neighborhood. The alias sums
are periodic in \(p\) by relabeling the aliases. This proves that the
full periodic symbol (5), joined with (4), is holomorphic on a
fixed strip around the real coarse torus and uniformly bounded
there. Contour translation gives exponentially decaying Fourier
coefficients with constants independent of depth. On a finite
period, sampling the same symbol periodizes this coefficient
kernel and preserves the uniformly weighted row and column
bounds. At \(k=0\) the bare Maxwell kernel is finite range.

## Local quadratic coordinates on the original forests

The same real estimates give \(c/\widehat p^2\le D_\mu(p)\le
C/\widehat p^2\) for all \(p\ne0\), with the low pole furnishing the
first bound near zero and the last pin furnishing it away from zero.
Compression and inverse give \(c\,d_1^\dagger d_1\preceq H_j
\preceq C\,d_1^\dagger d_1\) as quadratic forms, since the Maxwell
symbol on the transverse space is \(\widehat p^{\,2}I\).

At level \(j\), keep the original centered nonforest axes with its
roots to level \(j+1\) fixed. The original [one-step forest estimate][forest]
at zero terminal field implies
\(\|u_j\|_2^2\le C(\|d_1u_j\|_2^2+\|Q_j u_j\|_2^2)\) on these axes.
Thus the restriction \(L_j=H_j+c_jQ_j^\dagger Q_j\) to that space
has a uniform positive spectral lower bound. The uniform exponential
kernel of \(H_j\) and finite support of \(Q_j\) give an upper bound
on both its operator norm and weighted row and column sums.
Restriction to forest axes preserves these bounds.

For any one-Lipschitz real distance function \(\rho\), conjugating
\(L_j\) by multiplication with \(e^{\eta\rho}\) changes it in
operator norm by \(O(\eta)\), by the uniform weighted row and
column estimates. At small fixed \(\eta>0\), its resolvents along
a fixed contour enclosing the positive uniform spectral interval
are uniformly bounded after conjugation. This follows from the
ordinary resolvent identity and the uniform gap to the contour.
Apply the contour formulas for inverse and positive inverse square
root and localize \(\rho\) at each entry. The uniform exponential
entry bounds give weighted row and column bounds at a smaller
positive exponent by the four-dimensional volume count.

Complete the squares in increasing level order. If the given
terminal angle is \(u_k\), set
\[
 z_j=u_j-S_j u_{j+1},\qquad
 S_j=L_j^{-1} c_j Q_j^\dagger .
\]
The adjoint in this formula maps into the nonforest axes at level \(j\).
The minimization at each completed level is precisely the effective
energy \(H_{j+1}\) used above. Thus the full original quadratic energy
is exactly \(\langle u_k,H_k u_k\rangle+\sum_{j<k}
\langle z_j,L_j z_j\rangle\), with triangular Jacobian one in these
real coordinates. The shifts and the diagonal precisions and their
inverse square roots have uniform one-step spatial locality.
No spatial Hodge projector is needed in this coordinate change.

The proof concerns the identity linearization. Uniform locality and
relative coercivity of the true compact effective energy near curved
terminal fields, the full Majorana and curvature-source estimates,
and admission of the nonlinear output to the next input class remain
separate requirements.

[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189

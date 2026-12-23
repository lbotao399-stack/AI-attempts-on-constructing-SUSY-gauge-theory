# The joint color moment of six local planes

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D04, D06 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [two local arrays](wilson_clover_target_dec23.md) and
[the tile](wilson_clover_tile_dec23.md) through
**11e6ceb2366e19fa48a67a93ed9795da106922e4**.
Sections 1–3 use only a pure open gauge tile. They allow also
the [smooth collar](../overlap_adjoint_20261205/gauge_weight.md)
in the pure measure, using the quotient by its identity value.
This states no fermionic comparison between the two regulators.

## 1. Strict positivity and tensor form

For the linear curls on the infinite lattice let $K(p,q;0)$
be the per-color clover covariance of [the Fourier formula
(1)–(2)](../overlap_adjoint_20261205/overlap_edge_clovers_dec23.md),
blob **4ad99cdf9a9acfa936ddf223a5d45a1918927f6f**.
The same multiplier follows directly from [the Wilson
four-leaf calculation (1)](wilson_raw_contact_dec22.md).
For any increasing plane $p$ put $\kappa=K(p,p;0)$.
Indeed at one site, with $u_\mu=4\sin^2(k_\mu/2)$,
$$
 \kappa=\int_{[-\pi,\pi]^4}
   \cos^2(k_\mu/2)\cos^2(k_\nu/2)
   \frac{u_\mu+u_\nu}{\sum_{\rho\ {\rm axes}}u_\rho}
     \frac{d^4k}{(2\pi)^4}\in(0,1/2),\qquad p=\mu\nu .
$$
The diagonal is independent of $p$ by permutation and the
off-diagonals vanish by the odd sine on an unshared axis
or disjoint bond directions. The isolated zero is assigned
zero. Hence the limiting one-site Gaussian $Y$ has eighteen
independent centered real entries of variance $\kappa$.
For a full row rank array write $H=(YY^T)^{1/2}$ and
$P=H^{-1}Y$. Set $P=0$ off full rank.

For types $Y,P$ in that order, let $h_{i,p}$ be column
$p$ of type $i$. Then
$$
 \boxed{\begin{aligned}
 \mathbb E_{\rm G}(h_{i,p}\cdot h_{j,q})&=G_{ij}\delta_{pq},\\
 G&=\begin{pmatrix}
     3\kappa&\mathbb E_{\rm G}\operatorname{tr}H/6\\
     \mathbb E_{\rm G}\operatorname{tr}H/6&1/2
    \end{pmatrix},\qquad \det G>0 .
 \end{aligned}}                                                     \tag{1}
$$
Here $\delta_{pq}$ is the supplied two-form metric in the
increasing-plane basis and the dot uses the color metric.
Apply invariance under right orthogonal transformations.
The three traces are $\mathbb E_{\rm G}|Y|^2=18\kappa$,
$\mathbb E_{\rm G}\operatorname{tr}(YP^T)=
\mathbb E_{\rm G}\operatorname{tr}H$ and
$\mathbb E_{\rm G}\operatorname{tr}(PP^T)=3$.
Norms of arrays here are Euclidean. Equality in
Cauchy–Schwarz would give $Y=cP$ for one constant $c$
almost surely, contradicting the variance of $|Y|^2$,
which is $36\kappa^2$. Thus even the two different
readings of a single plane have positive determinant.
In particular there is no Hodge star cross term.

## 2. Uniform estimates on a pure tile

Take $V_T$ sites on a rectangular open tile with side
lengths between $n$ and $2n$, $n$ of order $1/a$.
Use $L=\lfloor\beta^{1/12}\rfloor$, $\delta=\beta^{-1/60}$,
$\ell=1+\log\beta$. Divide into boxes $Q$ of sides between
$L$ and $2L$, volume $v_Q$. Use the increasing-axis tree
and let $I_Q$ be the sites at least one step from every
boundary, so all their clovers lie in $Q$. For the internal
deficit sum $E_Q$ call $Q$ good when $\beta E_Q\le A v_Q$
for sufficiently large fixed $A$. In the following box means
express the color at every site in that same tree gauge.
Use zero at sites outside $I_Q$.

Except on a common set of pure probability at most
$e^{-c V_T\delta^4}$ we have, for any of the twelve
columns $h$ and any two $h,h'$ with expectations as in (1),
$$
 \boxed{\begin{aligned}
 &\beta E_T\le C V_T,\qquad
 \sum_{Q\ {\rm bad}}(v_Q+\beta E_Q)\le C V_T\delta^2,\\
 &\sum_{\substack{x\ {\rm omitted}\\
               \text{clovers internal to tile}}}|Y_x|^2
                                            \le C V_T\delta^2,\\
 &\sum_{Q\ {\rm good}} v_Q\left|
       \frac1{v_Q}\sum_{x\in I_Q\ {\rm sites}} h_x\right|^2
                                           \le C V_T\delta^2,\\
 &\sum_{Q\ {\rm good}} v_Q\left|
       \frac1{v_Q}\sum_{x\in I_Q\ {\rm sites}} h_x\cdot h'_x
                  -\mathbb E_{\rm G}(h\cdot h')\right|
                                           \le C V_T\delta .
 \end{aligned}}                                                     \tag{2}
$$
Omitted means outside all $I_Q$. On the same event we have
$$
 \sum_{\substack{Q\ {\rm good}\\x\in I_Q\ {\rm sites}}}
       \left[(|Y_x|-C_1\sqrt\ell)_+^2+
             \mathbf1_{\{\sigma(Y_x)\le2\delta\}}\right]
                   \le C V_T\delta^2 ,                             \tag{3}
$$
where $\sigma$ denotes the least of the three singular
values, with zeros counted, $C_1$ is sufficiently large
and $z_+=\max(z,0)$.

Use [the open chart and concentration §§2–4](../overlap_adjoint_20261205/overlap_slice_gaussian_dec23.md),
blob **c920957dcf576c378a5e22941f9d35d52ec70686**.
Its proof uses the pure open tile before any Pfaffian.
The partition lower bound and bad-box estimates use
$O(V_T/L)$ crossing faces and $O(V_T/L^4)$ boxes, also
for these lengths. The collar enters only by its upper
bound one and its lower bound on the comparison chart,
so the same proof includes the constant quotient one.
For the second line of (2) each scaled face square is
bounded by $2\beta E_f$, and the four-leaf averages have
bounded multiplicity. The number of omitted sites is
$O(V_T/L)$. For an omitted clover use the crossing
action tilt on its crossing faces and the bounded
Gaussian covariance of the internal face list on good
boxes, as in that proof. Bad internal faces are covered
by the first line. This gives the first two lines with
the stated exceptional probability.

On the good interiors each actual array differs by at most
$C/L$ from the Gaussian array in the chart coordinates,
using the four oriented sums of chart (3). The latter list
is obtained by a bounded linear operator on independent
standard normals. It consists of three independent copies
of the averaged rows of the open curl projection, with
precision $1-C_A/L$. We can estimate nonnegative errors
on the whole independent Gaussian list and discard bad
boxes before returning to the actual chart. The logarithmic
cost $C V_T\ell/L$ is $o(V_T\delta^4)$.

For each site in $I_Q$ the one-color six by six covariance
has eigenvalues between fixed positive constants. In fact
the clover of plane $\mu\nu$ at $x$ has a private bond in
direction $\nu$ at $x+\hat\mu$ with coefficient $1/4$.
It occurs in none of the five other clovers. The full
curl has norm at most $\sqrt{24}$ and its range equals
the tree-fixed curl range. Therefore the projection of
the combined face row with coefficients $z_p$ has squared
norm at least $|z|^2/(16\cdot24)$ by applying the adjoint
curl to that row. The upper bound follows by the bounded
multiplicity of the clover averages.

Let $\Sigma_x$ be this one-color covariance. Then
$$
   \sum_{\substack{Q\\x\in I_Q\ {\rm sites}}}
        \|\Sigma_x-\kappa 1\|_{\rm tr}\le C V_T/L .                  \tag{4}
$$
To see this, extend the open projections by zero, compare
with the periodic curl on the enclosing rectangle, and apply
the clover averaging operator on both sides. Its norm is
bounded by the finite multiplicity. The trace norm cost
is bounded by $C V_T/L$ by the common range after deleting
crossing rows as in open chart §4. Keeping just the diagonal
site blocks is contractive in trace norm by averaging
conjugations by independent site signs. The precision
difference costs $C V_T/L$ also. On the periodic rectangle
each block is the Fourier grid average of the clover
multiplier in §1. Its derivative off zero is bounded by
$C/|k|$ in the principal cube. A cell meeting the ball of
radius $C/n$ costs $C n^{-4}$, and summing the other cell
oscillations costs at most $C/n$ since $|k|^{-1}$ is
integrable there. This proves (4), including unequal sides.

## 3. Removing the singular cutoff

If $\sigma(Y)\le4\delta$, a unit combination of the **three
rows** has norm at most $4\delta$. A coefficient has modulus
at least $1/\sqrt3$. Its row lies within $4\sqrt3\,\delta$
of the span of the other two in six dimensions.
Conditional on those two Gaussian rows the covariance of
the third is still $\Sigma_x$. Projection onto a four-plane
orthogonal to the given span has bounded density. Hence
the probability is at most $C\delta^4$ at every interior
site. This argument does not require independent planes
on the open chart.

For $\sigma>0$, $Y=HP$ and $PP^T=1$. Differentiation gives
$$
 \begin{aligned}
 H\,dP(1-P^TP)&=dY(1-P^TP),\\
 H(dP\,P^T)+(dP\,P^T)H&=dY\,P^T-P\,dY^T .
 \end{aligned}
$$
In a diagonal basis of $H$ the second equation divides
by sums of eigenvalues, at least $2\sigma$. The two
orthogonal parts give $|dP|\le C|dY|/\sigma$.
Multiply $P$ by the linear cutoff from zero at $\delta$
to one at $2\delta$ in $\sigma$, constant outside.
It is globally $C/\delta$-Lipschitz by the line-segment
argument in the open comparison. Denote it by $P_\delta$.

Use the counting norm divided by $\sqrt{V_T}$ and pad
omissions by zero. The norm of the sitewise ramp equal to
one below $3\delta$ and zero above $4\delta$ has expectation
at most $C\delta^2$ and Lipschitz constant at most
$C/(\delta\sqrt{V_T})$. Gaussian concentration at excess
$\delta$ and the $C/L$ array discrepancy give (3) for
small singular values. The length excess follows the same
way from the uniform Gaussian tail with Lipschitz constant
$C/\sqrt{V_T}$. In particular the normalized discrepancy
between actual $P$ and Gaussian $P_\delta$ is at most
$C(\delta+1/(L\delta))\le C'\delta$ on the good interiors.
The Gaussian $Y$ list has bounded normalized norm on this
event after adding the corresponding length test at zero.

For $Y$ and $P_\delta$ the component means vanish by color
rotation. The Gaussian expectation of the squared norm
of their box-averaged list is at most $C/(\delta^2 L^4)$
by Poincaré on each averaged component. Its norm has
Lipschitz constant at most $C/(\delta\sqrt{V_T})$ by
orthogonal averaging. This proves the third line of (2).

For the last line use polarization, taking the Euclidean
length of a single column or the sum of two columns.
Write $r_Q$ for its root mean square on the box with the
cutoff and zero padding, and $r_*$ for the square root
of its full Gaussian second moment at covariance $\kappa 1$
without the cutoff. The Lipschitz constant of $r_Q$ is
$C/(\delta\sqrt{v_Q})$, so its variance is at most
$C/(\delta^2 v_Q)$. For a single site couple the input of
covariance $\Sigma_x$ to that of covariance $\kappa 1$
using the same standard normal in the two square roots.
The root mean square of the input difference is at most
$C\|\Sigma_x-\kappa 1\|_{\rm tr}$ by diagonalizing $\Sigma_x$.
For the output use the Lipschitz bound and remove the
cutoff on the reference at root mean square cost
$C\delta^2$. The reverse triangle inequality on the
padded box list now gives
$$
 \frac{1}{V_T}\sum_{Q\ {\rm boxes}} v_Q
   \left|\sqrt{\mathbb E r_Q^2}-r_*\right|^2
          \le C\left(\frac1{\delta^2 L}+\delta^4\right).
$$
Indeed (4) bounds also the sum of squared trace differences
up to a constant, and omitted sites contribute $C/L$.
For a nonnegative $r_Q$ its mean-square distance from
$\sqrt{\mathbb E r_Q^2}$ is at most twice its variance.
Consequently the expected normalized norm of the deviations
from $r_*$ is at most $C/(\delta\sqrt L)+C\delta^2\le C'\delta$.
This norm has Lipschitz constant $C/(\delta\sqrt{V_T})$.
Apply concentration, restrict to good boxes, restore
the actual arrays and use Cauchy–Schwarz against the sum
of root mean squares. Polarizing the squares proves (2).
All the tests are finite in number, and the failure bound
absorbs that number.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

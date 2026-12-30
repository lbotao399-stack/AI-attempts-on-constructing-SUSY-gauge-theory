# A fourth-order Gaussian law is incompatible with the stress charge in a gapped sector

Li Botao operating, OpenAI Codex GPT-6, 30 December 2026 UTC. Task #305,
adjoint overlap, U1.U18–U19. This argument concerns **one reconstructed
vacuum**, after proving its gap. It must never be used as an input to
the Ward identities, the reconstruction or the proof of the gap.

## Statement

Use the conventions of [GoT.Defs](../gap_of_theory_20261227/GoT/Defs.lean)
and [LatticeGap.Nonfree](../lattice_gap_statement_20261229/LatticeGap/Nonfree.lean).
Let $T$ satisfy `GoT.SYM T` and `GoT.MassGap T`. Then
`LatticeGap.GaussFour T` is false. For this contradiction it suffices to
impose its centered Wick formula on the even labels in $T.\mathrm{dim}(6)$.
We do not assume a Fock realization or any six-point relation.

This gives a second way to discharge the first clause of `Nonfree`.
The [collision argument](collision.md) is useful independently, for
example before a gap is known. The other two exclusions, for a
Majorana bilinear and for canonical short-distance behavior, are
different questions.

Write $D=\mathcal H^\infty$ for the smooth translation vectors, $U(x)$ for
translations, $H=P^0$ and $\Omega$ for the normalized vacuum. Every
operator product and commutator below is on $D$. A star on an operator
means the **formal** adjoint there, obtained by conjugating the test,
applying the star on labels and reversing the order. All our operators
and their formal adjoints preserve $D$. We never commute unbounded
closures. The Fourier symbol of a test is
$\widehat f(p)=\int f(x)\exp(i(x^0 p^0-\mathbf x\cdot\mathbf p))\,dx$.
The spectrum is in $C_m=\{0\}\cup\{p^0\ge0,\ p^2\ge m^2\}$ with
$m>0$. Write $C$ for the closed forward cone.

We use the following consequences of the stated domain conditions.

* The joint calculus exists by the positive-energy translation
  construction. Its projections off $C_m$ vanish by `null_off_closed`.
  For vectors of bounded energy all joint spectral supports are compact,
  since $|\mathbf p|\le p^0$. Such vectors are in $D$ and are dense
  in every energy norm on $D$. See `GoT.Proof.LowEnergy` and
  `GoT.Proof.EnergyDense` in the pinned
  [continuum proof](../gap_of_theory_20261227/README.md).
* Write $A_V(f)$ for a smeared field and $f_x(y)=f(y-x)$.
  Translation covariance reads $A_V(f_x)=U(x)A_V(f)U(-x)$.
  The field bound at every energy power ensures continuity in the
  Schwartz topology, and convergence of any fixed product on smooth
  vectors when its tests converge. For two factors this follows by
  subtracting the products one slot at a time, using the first
  factor's energy loss as the output order for the second. The
  argument iterates for a fixed finite product.
* In particular for fixed $v,w\in D$ there is a bound
  $$|\langle w,A_V(f)v\rangle|
     \le C_V\|(1+H)^Nw\|\,\|(1+H)^Nv\|\,\|f\|_{L^1}.\tag{1}$$
  Here one needs the point-field result, not just continuity on
  Schwartz space. Use `GoT.Proof.PointField`, which follows from
  positive energy, translation covariance and the energy estimates.
  Its point form has exactly this bound without $\|f\|_1$, uniformly
  under simultaneous translation of its arguments, since $U$ commutes
  with $H$. Integrating proves (1). In particular all weak
  convolutions below can be computed by Fubini. The bound applies to
  a matrix element of a commutator with a fixed smeared field by
  moving that field to the right or its formal adjoint to the left.

## 1. The fourth moment fixes local commutators

Set $X=A_V(f)$ and $Y=A_W(g)$ for compact tests and even labels in
$T.\mathrm{dim}(6)$. Write $X_c=X-\langle X\rangle I$, with brackets
denoting vacuum expectation. The label space is star-stable, and the
adjoint preserves parity by `GoT.Proof.AdjointAlgebra`. Under the
hypothetical Gaussian law, subtracting its two formulas with the last
two arguments reversed gives
$$
   \langle L_c M_c [X,Y]\rangle
       =\langle L_c M_c\rangle\langle [X,Y]\rangle .              \tag{2}
$$
Indeed the two crossed products occur in both expansions. Take
$(L,M)=(Y^\ast,X^\ast)$ and $(X^\ast,Y^\ast)$ and subtract.
Centering does not change a commutator. Thus for $B=[X,Y]$,
$\langle B^\ast B\rangle=|\langle B\rangle|^2$. Consequently
$(B-\langle B\rangle I)\Omega=0$. There was no assumption about
third moments.

Here is the separating argument needed for this last vector equality.
Let $L=B-\langle B\rangle I$ and let $\psi$ be any compactly smeared word
on $\Omega$, including words containing odd fields. For $x$ in a small
neighborhood of a sufficiently distant purely spatial point, both
original test supports are spacelike to every support of the translated
word. The two fields are even. Commuting each of them through the
word, using translation covariance and vacuum invariance, gives
$L U(x)\psi=0$. For $w\in D$,
$$F(x)=\langle L^\ast w,U(x)\psi\rangle$$
therefore vanishes on that neighborhood.

On every line $b+t u$ with $u$ future causal this
function is the boundary of
$\int e^{iz u\cdot p}\,d\mu_{b,w,\psi}(p)$ for $\operatorname{Im}z>0$.
The complex measure is the matrix coefficient of the joint resolution
with the phase $e^{ib\cdot p}$. It is finite by Cauchy–Schwarz on
disjoint spectral projections. Since $u\cdot p\ge0$, the integral is
continuous on the closed upper half-plane and analytic inside. On
each compact subset of the interior the differentiated integrand is
bounded by $\sup_{s\ge0}s e^{-cs}<\infty$ for some $c>0$. Zero on a
real interval implies zero on the line by reflection and uniqueness.
In [Line.lean](SectorGap/Line.lean), we polarize four positive measures
and use a square inside the strip. If the interval is $(c-r,c+r)$,
a square centered at $z$, with half side $\operatorname{Im}z$, touches
the interval along its entire lower side when
$|\operatorname{Re}z-c|+\operatorname{Im}z<r$. The product over its
four rotations vanishes on the boundary, hence at the center. The
identity theorem then gives the conclusion on the whole strip.

Specifically, the separation holds if $|\mathbf x|-|x^0|>R$ for
a sufficiently large $R$ depending on the word and both compact
tests. Write $u=(1,1,0,0)$. At any $t>R+1$, apply the line result
to $s\mapsto F(s e_0+t u)$ on $|s+t|<1$. At $s=0$ this gives
$F(tu)=0$. Applying it along $u$ now gives $F(0)=0$.
So $\langle L^\ast w,\psi\rangle=0$ for every compact word. Their
span is dense by `SYM.cyclic` at order zero and smooth-vector
density. Thus $L^\ast w=0$ for every $w\in D$, hence $L=0$ on $D$.

We have proved
$$[X,Y]=\langle [X,Y]\rangle I\quad\text{on }D.                 \tag{3}$$
To extend this identity to Schwartz tests, insert the point form
one slot at a time. For instance, with $Y$ fixed, the weak kernel of
$[X,Y]$ on $w,v$ is the difference of the field kernels for
$(w,Yv)$ and $(Y^\ast w,v)$. Both are bounded and continuous by
(1) and `GoT.Proof.PointField`. A continuous function is determined
by its integrals against all smooth compact tests, so (3) holds
first for every $f$, then by reversing the commutator for every $g$.
See [BoundedForm.lean](SectorGap/BoundedForm.lean) and
[Wick.lean](SectorGap/Wick.lean).

## 2. A narrow band with one sign of energy transfer

Take a compact $K\subset B(0,m/2)$ in Euclidean momentum norm and a
Schwartz test $f$ with $\operatorname{supp}\widehat f\subset K$.
We will use the four real linear functionals
$$
 \ell_0(p)=\tfrac32p^0,\qquad \ell_j(p)=p^0+\tfrac12p^j
 \quad (1\le j\le3).
$$
On $C$ each is at least $p^0/2$, and they separate $0$ from every
other point jointly. Fix one of them, $\ell$. Assume first that
$\ell(K)\subset(-\infty,-d]$ with $d>0$.

We spell out the transfer rule used here. If $v$ has compact joint
spectral support $P$, then $A_V(f)v$ has spectral support in $P+K$.
It suffices to show this with $P$ enlarged by an arbitrarily small
compact neighborhood. Choose a Schwartz $b$ whose symbol is smooth,
compactly supported in this enlargement and one near $P$. Thus
$U(b)v=v$, where $U(b)=\int b(x)U(x)\,dx$. Let $c$ have smooth
compact symbol supported off the sum of the enlargement and $K$.
Using the covariance, for $w\in D$ we have
$$
\begin{aligned}
 \langle w,U(c)A_V(f)U(b)v\rangle
  &=\int dx\,dy\, c(x)b(y)
        \langle w,A_V(f_x)U(x+y)v\rangle\\
  &=\int ds\,\langle w,A_V(k_s*f)U(s)v\rangle,\quad
       k_s(x)=c(x)b(s-x).
\end{aligned}                                                    \tag{4}
$$
Bound (1) gives absolute integrability by a constant times
$|c(x)b(y)|\,\|f\|_1$. The support of $\widehat k_s$ is contained
in $\operatorname{supp}\widehat c-\operatorname{supp}\widehat b$ by
the product formula for Schwartz functions. This set misses $K$, so
$k_s*f=0$. Such $c$ detect every point outside the compact sum by
the joint calculus. This proves the transfer rule. In fact one need
only use (4) with $c$ replaced by $a-a*d_0$ for arbitrary Schwartz
$a$ and a test $d_0$ whose symbol is one near the compact sum.
It gives $U(d_0)A_V(f)v=A_V(f)v$ by `GoT.Band.eq_of_smear`. The
same support computation works with this noncompact symbol since
$\widehat b$ is compactly supported.

Put $X=A_V(f)$, where $V$ is even of dimension at most three in
physical units. The formal adjoint $X^\ast$ has opposite transfer
$-K$. Both $X\Omega$ and $X^\ast\Omega$ vanish. In fact neither
$K$ nor $-K$ meets $C_m$. By (3), $[X,X^\ast]=0$ on $D$, and in
particular
$$\|Xv\|=\|X^\ast v\|\qquad(v\in D).                            \tag{5}$$
Every compact-spectral-support $v$ is killed by a power of $X$.
After $n$ applications the upper bound on $\ell$ is at most
$\max_P\ell-nd$, which becomes negative. To descend from $X^n v=0$
for $n\ge2$, (5) gives $X^\ast X^{n-1}v=0$. Pair with $X^{n-2}v$
to get $\|X^{n-1}v\|^2=0$. Hence $Xv=0$. Since these vectors are
dense, $X^\ast w$ is orthogonal to a dense set for every smooth $w$.
Therefore $X=0$ on $D$. The argument with $X^\ast$ handles positive
$\ell$ on $K$. This step uses only the formal adjoint and the invariant
domain. In particular, inferring strong commutation of self-adjoint
extensions from (3) would be unnecessary.

Now let $K$ be any compact subset of the **punctured** ball
$B(0,m/2)\setminus\{0\}$. The eight open half-spaces
$\{\pm\ell_j>0\}$ cover it. A smooth partition of the symbol into
these sets yields finitely many compact pieces of the preceding kind.
Explicitly, compactness gives $d>0$ such that the closed sets
$K\cap\{\pm\ell_j\ge2d\}$ cover $K$. For each choose a smooth
compact cutoff $a_i$ supported in $\{\pm\ell_j>d\}$ and equal to one
near its closed set. Use the pieces
$a_i\prod_{k<i}(1-a_k)\widehat f$. The last remainder is zero.
Taking inverse transforms proves
$$
  A_V(f)=0
  \quad\text{if }\operatorname{supp}\widehat f
       \subset B(0,m/2)\setminus\{0\}.                          \tag{6}
$$
Only tests with compact symbols are needed below. The tilted
functionals are essential. Testing energy alone would leave all
zero-energy spatial transfers uncontrolled.

## 3. Propagating the missing transfers to the energy density

The property in (6) defines a linear space of labels, with the same
ball for every label. It is closed under derivatives, since they
multiply the symbol by a linear function under `SYM.field_der`.
If a label and its parity image belong to the space, both of its
charge variations belong, directly by `SYM.variation`. A variation
of a homogeneous label has the opposite parity by the label algebra.

The four spin components $R_{\beta\dot\beta}$ and $\bar\phi$ are
even and in dimension at most three by `R_vector` and `φ_scalar`.
Thus (6) holds on each. Use `δR`,
$$
  J_{\beta\dot\beta,\alpha}
    =\delta_\alpha R_{\beta\dot\beta}
       +\tfrac43 r\,\epsilon_{\alpha\beta}
          \bar\delta_{\dot\beta}\bar\phi .
$$
This gives (6) for the odd $J$ and hence for $\bar\delta J$. To invert
the spin components use
$V_\mu=\frac12\sum_{\alpha,\dot\alpha}
\overline{t^\mu_{\alpha\dot\alpha}}\,V_{\alpha\dot\alpha}$
with $t^0=1$, $t^j=-i\sigma_j$ as in `GoT.tm`.
By `δbJ` and $a>0$ this yields (6) for
$\Theta_{\mu\nu}+\frac12\mathcal C^1_{\mu\nu}
+\frac14\mathcal C^3_{\mu\nu}$.
Both improvements are linear combinations of derivatives of $R$,
so (6) holds for the physical energy density $D_0=-\Theta_{00}$.
No statement about the Gaussianity of a dimension-four field is
being made.

## 4. Treating the origin and using the large charges

Choose a Schwartz function $\eta$ with smooth compact symbol
supported in $B(0,m/2)$ and equal to one near zero. In particular
$\int\eta=1$. If $V$ satisfies (6), then
$$ A_V(\eta_y)=A_V(\eta)\quad\text{for each }y.                \tag{7}$$
Indeed, write $b_R(x)=R^{-4}\eta(x/R)$ for $R\ge1$.
Its symbol is $\widehat\eta(Rp)$. Both $\eta-b_R$ and its
translate have symbol supported in the punctured ball. By (6)
the left and right sides of (7) can equally be evaluated on
$(b_R)_y$ and $b_R$. Bound (1) reduces the difference to
$$
 \|(b_R)_y-b_R\|_1=\|\eta_{y/R}-\eta\|_1\longrightarrow0.
$$
For $|y/R|\le1$, bound the first derivative on each segment by
$C(1+|x|)^{-5}$, which is integrable in four dimensions. This is
the estimate in [Shift.lean](SectorGap/Shift.lean). Thus for every
Schwartz $g$, Fubini and commutativity of convolution give
$$
 A_V(\eta*g)=\int g(y)A_V(\eta_y)\,dy
             =\left(\int g\right) A_V(\eta).
$$
All these identities are on the smooth domain, as in
[Plateau.lean](SectorGap/Plateau.lean). The conclusion allows a
nonzero translation-invariant part.

Use the fixed compact charge profile $f$ of
`GoT.WardLib.StressCharge.win_profile` at radius $3$.
It has a time density supported in $[-3,3]$ with integral one
and a spatial cutoff equal to one on the ball of radius $6$.
Scale $F_R(x)=R^{-1} f(x/R)$ for $R>0$. For $|x|\le R$,
$(F_R)_x$ is a charge profile with $\tau=4R$, $r=5R$. Indeed
the time support expands by at most $R$ on either side and its
integral is unchanged. Every spatial point of the ball of
radius $5R$ is within $6R$ of $\mathbf x$. Moreover,
$\int F_R=R^3\int f$ and $\|F_R\|_1=R^3\|f\|_1$.

Fix any compactly smeared field $B$ in a diamond of radius $\rho$
and $w,v\in D$. Define
$$
 J(R)=\langle w,[A_{D_0}(\eta*F_R),B]v\rangle
   =\int\eta(x)\langle w,[A_{D_0}((F_R)_x),B]v\rangle\,dx.     \tag{8}
$$
The first expression and (7) give $J(2R)=8J(R)$.
In the second expression when $|x|\le R$ and $R>2\rho$, the
matrix element is exactly $z=\langle w,[H,B]v\rangle$ by
`SYM.stress_charge`, since $5R>2\rho+4R$.
On the complement it is bounded by $C_{w,v,B} R^3\|f\|_1$
by (1). Thus the integrand for large $R$ has integrable majorant
$|\eta(x)|(|z|+C_{w,v,B}\|f\|_1|x|^3)$. Dominated convergence
gives $J(R)\to z$. The two radii imply $z=8z$, hence $z=0$.
See [Radii.lean](SectorGap/Radii.lean) and
[ChargeTest.lean](SectorGap/ChargeTest.lean).

In particular $[H,B]=0$ on $D$ for $B=A_{\lambda_1}(g)$ and every
compact test $g$, where $\lambda_1=\delta_1\phi$. So $HB\Omega=0$.
Apply the form gap to $B\Omega-\langle B\rangle\Omega$ to see that
$B\Omega$ is proportional to $\Omega$. The variation identity and
$Q_0\Omega=0$ now give $A_{\delta_0\lambda_1}(g)\Omega=0$.
This field is even. The separation argument of §1 forces the
operator to vanish for every compact $g$. Field injectivity gives
$F=2\delta_0\lambda_1=0$, contradicting `F_ne`.
This completes the obstruction.

The last step also proves an unconditional statement within `SYM`.
There exists a compact $g$ with $Q_0 B\Omega\ne0$.
The vector $B\Omega=Q_1 A_\phi(g)\Omega$ has negative parity and
is orthogonal to $\Omega$. In a gapped sector, the closed band
$[0,m]$ therefore has zero measure on this **nonzero odd vector**.
This and extremality on the polynomial algebra are recorded in
[Particles.lean](SectorGap/Particles.lean).

## Dependency boundary

The only use of the gap here is downstream of the sector construction.
For the selected theory the gap follows from the normalized current,
short-distance products and decoupling of the vacuum. The proof of the
gap uses neither Wick exclusion nor a nonzero collision defect.
A Gaussian state with a gap but without the stress-current multiplet
and its charge action is outside this argument. Also, the averaging
of distinct vacua need not preserve a Wick relation or the unique
zero eigenspace. Apply the result separately in each sector, with its
own positive $m$.

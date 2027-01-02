# A second integration of the exact octet density

OpenAI Codex, 2027-01-01. C15. Use the frozen [input class](../../research/overlap_adjoint_20261205/overlap_full_activities_domain_dec24.md),
[quadratic reserve](../../research/overlap_adjoint_20261205/overlap_full_activities_reserve_dec24.md)
and [localized lift](../../research/overlap_adjoint_20261205/overlap_full_activities_lift_dec24.md)
as the comparison. This note gives the domain, group-specific
coordinates and reference constructions. [Large sets](reserve.md)
and [summation](gas.md) prove the estimates. All norms below are
on real compact links. The regulator, spin signs, blocking and
orders of the exterior algebra are those of finite and block.

## 1. Statement and input norm

Take the cubes in tiles (1), $i\ge j$, $j$ sufficiently large,
now with $0\le m\le1$ including zero. Fix $k\ge4$ real derivative
orders. Let $N_c$ denote site count at the current scale, and
$V$ the outgoing link array. We integrate from spacing $a$ to
$3a$ and from $3a$ to $9a$. In each step the following input
description is in terms of the **current** links $U$, field
$\lambda$, and original independent tags $\eta$. With $s_p=
\|1-U_p\|_{\rm HS}^2$, $F_p^+=\Pi_0(U_p-U_p^*)/2$, write
\[
\begin{split}
 \rho={}&
  e^{v_0 N_c+W(U)+\lambda^T CA(U)\lambda/2-\beta d\sum_p s_p}
         \prod_p c_p
  \sum_{\mathcal L\ {\rm disjoint}}\!
      \prod_{X\in\mathcal L} z_X\!
      \prod_{p\notin H(\mathcal L)} q_p
      \prod_{\alpha\notin D(\mathcal L)} e^{-\beta R_\alpha}.        \tag{1}
\end{split}
\]
Keep individual labels on connected supports, including repeated
supports. The family in (1) has disjoint supports, with all
omitted factors' dependencies in the support of their owner.
$H,D$ are the unions of the lists of omitted cutoffs and
positive terms. Each $z_X$ is even including tags. The factors
$c_p$ are permanent smooth caps described in §2. No deletion
affects them or the term with $d>0$. The $R_\alpha$ are local
positive semidefinite quadratic forms on **independent** lists
of eight-real-component face entries evaluated on $F_p^+$,
with smooth link-dependent coefficients. Their ranges, incidence
counts and coefficient derivatives through $k+3$ are bounded as
specified below. $W$ is a sum of local real scalars. $CA$ is skew,
$J\bar A J^{-1}=A$ for the spin matrix of finite §2 and
$A=\Gamma A^*\Gamma$. The lift is accretive as in §4.
Use gauge covariance and the actual AP signs, also on crossed
supports.

For each coefficient sum suprema over the whole local tuple
at each ordered link derivative through order $k$, weighting
the sum of order $l$ by $\rho_g^l/l!$. The derivatives are
left translations in eight orthonormal HS directions. Include
the products of field radius $r$ and tag radius $h$ on
canonical exterior entries. Denote the sum by $\|\cdot\|_{r,h,\rho_g}$.
Leibniz and the shuffle count give submultiplicativity. Use
\[
 \sup_x\sum_{X\ni x} e^{s|X|+\Delta|D(X)|}
                         \|z_X\|_{r,h,\rho_g}.                      \tag{2}
\]
Supports include endpoints, all dependence, connecting paths,
tag locations projected to cells and tests for exclusions.
Use the same norm with block operator entries for local matrices,
summing both endpoint choices at a root. For $A,W$ use orders
through $k+1$ at fixed positive radii and no deletion price.
The matrix estimate controls rows and columns. To root a
product, root one factor and use the remaining absolute weighted
row or column sums, as in compact §3.

At the bare scale $v_0=6(\beta+\log w(1))$, $W=0$, $d=1/6$,
$A=D_m$, $q_p=w(U_p)/w(1)$ and the positive list is empty.
Original tags give the singleton deviations
$e^{\eta_x^T\lambda_x}-1$ bounded by $(1+rh)^{32}-1$.
This includes all $32N_c$ independent tags. The massless
statement is on the actual unintegrated density. At every
output all exterior coefficients and all their prescribed
derivatives obey (2) with the constants in gas §4. In
particular the first output lies in the input class for the
second transformation. We prove it also for incoming labels
with those bounds, holding the displayed reference and
positive lists fixed. The second transformation uses their
local values directly. At both outputs the 68 readings and
exact complement are as in gas §5. The same thermally
normalized integral is restored upon final integration.
This statement does not give a small lower bound for the
marginal body or a uniform ratio estimate after integrating
all retained fields.

## 2. Compact coordinates through the second application

One application of the ordered product map sends each coarse
plaquette to a product of nine conjugate fine plaquettes with
orientation, by filling the $3$ by $3$ square one plaquette
at a time. Thus the full first image, **including each tag
coefficient**, is zero when any coarse chord exceeds $9/120$.
At its presentation (1) insert $c_p=1$ through $9/120$ and
zero from $1/12$, using a smooth decreasing interpolation of
squared chord. This is an identity of smooth densities, also
where the scalar vanishes. At the bare scale the original
collar already enforces the stronger bound $1/120$ and
$c_p=1$. At the second output take $c_p=1$. The statement
does not require that individual polymer terms vanish where
their sum vanishes. They all retain the new permanent cap in
the **second input**.

Use quartic §2 on the actual retained lines. Each hard
link, relative to the zero-hard reference $R_e(V)$ (identity
internally and the prescribed coarse link on crossings), is
within 18 incoming face chords of identity in the tree frame.
For a crossing link the tree-closed path is straightened by
interchanging the three longitudinal steps with at most
six transverse ones. All interchanges lie on nondouble
crossings based in that cell. For internal links six
interchanges suffice. At either input the hard chord is
therefore at most $18/12=3/2$. Each principal eigenangle
has modulus at most $2\arcsin(3/4)$, and the vector of angles
has Euclidean norm at most that same bound, by monotonicity
of $\arcsin t/t$ and the sum of squared eigenchords. Its
sum is an integer multiple of $2\pi$ of modulus less than
$\sqrt3\cdot1.70<2\pi$, hence zero. Write
$U_e=\exp(v_e)R_e(V)$ on the 240 hard links per cell.
Use Lebesgue measure on $\mathfrak{su}(3)$ in HS coordinates
with normalized Haar density
\[
 \mathcal J(v)=\mathcal J(0)\,\omega(|v|)
       \prod_{i<j}\operatorname{sinc}^2((\alpha_i-\alpha_j)/2),
       \qquad \operatorname{spec}(v)=\{i\alpha_i\}.
\]
Here $\mathcal J(0)$ is the reciprocal Riemannian volume
of $SU(3)$ in this metric and $\omega=1$ through $1.8$,
zero from $2.2$. The chart is injective on its support and
the expression smooth by the determinant of the exponential
differential in compact §2. On it $|v|\le2\|1-\exp v\|_{\rm HS}$.
No global logarithmic parametrization of the group is used.
All 80 frame matrices per cell have probability Haar law
in these coordinates, with the frame changes applied to
tags and noninvariant variables. Retain the caps until after
this substitution. The smooth extension to all hard vectors
then preserves the integral on every outgoing link array.
The entire boundary of each chart lies where the extra
cutoff vanishes. Small perturbations of the integration
parameters require no change of chart.

## 3. A positive reserve in eight real directions

Let $I_X$ contain all positive incoming faces based in cell
$X$ or its four forward neighbours, with copies counted in
the sum over $X$. Write $s'_P=\|1-V_P\|_{\rm HS}^2$. Take
\[
 M=4096[1+240(4\cdot144)^2],\qquad d'=d/(10M).
\]
Split the gauge energy divided by $\beta$ into
\[
 d'\sum_e|v_e|^2+d'\sum_P s'_P+\sum_\gamma R_\gamma(v,V).
\]
Here and below $e$ in the sums of $v$ denotes a hard link.
Use as pieces the following for each $X$,
\[
 \frac d{10}\sum_{p\in I_X}s_p
      -d'\left(\sum_{e\text{ based in }X}|v_e|^2+
                     \sum_{P\text{ based in }X}s'_P\right),         \tag{3}
\]
$d s_p/2$ per incoming face, and all undeleted incoming
positive terms. The fivefold count gives the exact split.
On the chart (3) is nonnegative by the 18 swaps, the
nine-face product and $240(2\cdot18)^2+6\cdot9^2\le M$,
using the maximum chord in $I_X$. The other pieces are
nonnegative. Only inherited positive terms can be deleted.

At the zero-hard reference each incoming face is identity
or, on a double crossing, a copy of $V_P$. Write the four
perturbed link factors as ordered exponentials of orthogonal
rotations of the signed $v_e$ followed by this reference
face. Denote the sum of those rotated generators by
$(B_V v)_p$ and copying to double crossings by $J_C$. Form
$Q_\gamma(v,f)$ on independent real traceless anti-Hermitian
$f_P$ by replacing $s_p$ by $|(B_V v+J_C f)_p|^2$,
$F_p^+$ by $(B_V v+J_C f)_p$, and $s'_P$ by $|f_P|^2$,
freezing smooth coefficients at the reference. Do this
on the full list before any deletion. Positivity holds
at every $V$. Indeed differentiate the nondouble fill at
zero hard fields. Every conjugator derivative cancels on
its identity face, so each $|v_e|$ is bounded by 18 times
the indicated linearized maximum. A double face at $X$
gives $|f_P|$ bounded by $(1+4\cdot18)$ times that
maximum over $I_X$. Thus $240\cdot18^2+6(1+4\cdot18)^2<M$.
This proves positivity also for the form from (3).

For $f_P=\Pi_0(V_P-V_P^*)/2$ the local error between
$R_\gamma$ and $Q_\gamma$ is bounded by
$C_\gamma(\|v\|_{\rm loc}+\|1-V_P\|_{\rm loc})^3$ when
the local faces and hard coordinates are small. In fact
orthogonal projection of $V_P-1$ onto the traceless
anti-Hermitian subspace gives $f_P$, with the orthogonal
remainder of order two by the exponential chart. In particular
\[
                   0\le s'_P-|f_P|^2\le C(s'_P)^2 .                \tag{4}
\]
The local inverse of this projected coordinate exists
since its differential at identity is identity. Multiplying
the four exponentials and allowing a first-order change
in the smooth coefficients proves the cubic estimate.
Treat rotations as independent bounded matrices in this
Taylor expansion and substitute their actual values.
The integral Taylor formula retains three small factors
under scaled derivatives as in gas §3. Equation (4) holds
globally by compactness away from identity. The permanent
chord detects both nontrivial central elements although
their projected coordinates vanish.

## 4. The fermion reference and its next lift

Write $L=A+Q^TQ$, $G=L^{-1}$. With $n'$ outgoing sites the
scalar from the Grassmann integration is
$3^{-16n'}\mathrm{Pf}(CL)$. The retained matrix, mean and
field contraction are respectively
\[
       A_c=3(1-QGQ^T),\qquad M_f=\sqrt3 GQ^T,\qquad -G C^{-1}.       \tag{5}
\]
Use the exact square completion of lift §5 on the full
polynomial, by differentiating coordinate tags. Real
accretivity ensures positivity of the Pfaffian by the
straight segment from identity with both real symmetries.
For the original step use $1/30000$ from lift §1 only on
the admitted support. The cap factors kill all other
fields there. The localized expansions of $G$, (5) and
$\log\mathrm{Pf}(CL)$ of compact §3 extend over arbitrary
tuples as smooth sums, keeping gauge covariance and the AP
law by the invariant block guards. Enforce the two real
matrix symmetries by averaging the two commuting involutions
if necessary. These extensions are only comparison data
off the support.

For clarity, the same expansion works on any inherited
reference with norm $\|L\|\le M_1$ and lifted real part
$\ge c_1>0$. Choose $t>\max(1,2M_1^2/c_1,2c_1)$.
Then $Y=1-L/t$ has norm at most $q=\sqrt{1-c_1/t}<1$.
Truncate its local expansion at support size $T$ to
$Y_0$ with norm at most $q_0=(1+q)/2$. The tail $E$ in
the rooted norm at half exponent costs $C e^{-sT/2}$.
Guard blocks of $Y_0^j$ as in compact §3 at squared HS
scale $32q_0^{2j}$. A chunk of length $n$ with
$2\sqrt{32}(2n(T+1)+3)^4q_0^n<1/32$ has row and column
bounds below $1/4$ at small positive exponents and derivative
radii. Indeed its ball size is finite and the derivatives
of each fixed partial product are bounded by the finite
ordered product rule, also for sums on a fixed support
by the given norm. The sum $R_0=\sum Y_0^j$ of concatenated
chunks and residues has row and column bounds at most
$64\sqrt{32}\sum_{j\ge0}(2j(T+1)+3)^4q_0^j$. Increase
$T$ before choosing the chunk and radii so this bound times
the tail is below $1/8$. Use
\[
 G=t^{-1}(1-R_0E)^{-1}R_0,\quad
 \log\mathrm{Pf}(CL)=16N_c\log t-
 \tfrac12\Re\sum_{j\ge1}\operatorname{Tr}(Y_0^j+(R_0E)^j)/j .
\]
These identities follow from $L=t(1-Y_0)(1-R_0E)$ on the
required domain. Rooting one chunk gives the required
connected norms. Choose the finite orders up to $k+3$
at the first construction so the second one uses at least
$k+1$ orders. Neither construction of kinetic matrices
requires the gauge whitening parameter below.

At the zero-hard reference let $A_0(V)=A_c(R(V))$.
For the first output at identity,
$\Re D_m\ge \nabla^*\nabla/32$ with forward differences
on the fine space. Indeed in the symbol of finite §2 for
$w=\sum(1-\cos t_\mu)\le1$, $\Re D\ge w/2$ since the
denominator is at least one. For $w\ge1$ it is at least
$1/2\ge w/16$. The same holds under the mass continuation.
For $z=\sqrt3 GQ^T x$, completion gives
\[
 \Re\langle x,A_0x\rangle=\Re\langle z,Az\rangle+
                        \|\sqrt3 x-Qz\|^2,\qquad
 3\|\nabla x\|^2\le18\|\nabla z\|^2+32\|\sqrt3 x-Qz\|^2 .
\]
Use $\|\nabla\|\le4$ and $\|\nabla Qz\|\le3\|\nabla z\|$
by telescoping the three translates with the AP signs.
The output inherits coefficient $1/192$ in front of
$\nabla^*\nabla$ and similarly $1/1152$ at the second
output. By the Neumann cell inequality of lift §1 the
respective free next lifts $B=A_0+Q_{\rm next}^T Q_{\rm next}$
have the same positive lower bounds $\mu$.

Here is the extension of that bound to all compact arrays.
Let $M_2\ge1$ dominate the rooted norm of $B$ at exponent
$s>0$ including first derivative sums. Average the forms
restricted to all cubes of side $l$, with weights $l^{-4}$.
The error has operator norm at most
$M_2\sup_{n\ge1}n e^{-sn}/l$, by counting cubes separating
the endpoints. Choose $l$ making this below $\mu/8$ and
$T$ with $2M_2e^{-sT}<\mu/8$. Use periods above
$8(l+2T+6)$ and enlarge the cubes by $T+3$ sites on each
side. On an enlargement with every chord at most $\theta$,
move the seam outside and use a fixed tree frame. All
link logs have norm at most $32(l+2T+6)^2\theta$ by
the elementary filling bound for the cube. Choose this
quantity below $\min(1/2,\mu/(8M_2))$. Comparison to
the free form on the cube is now within $\mu/4$ by
the tail and the derivative sums, since all supports
through $T$ lie in the enlargement. No globally flat
extension of the links is required.

On each cube add $(M_2+\mu)$ times one minus the product
of face switches on its enlargement, one through $\theta/2$
and zero from $\theta$, with the same weight $l^{-4}$.
Summing gives a local nonnegative diagonal $P(V)$ scalar
in spin and colour. The failing cubes have the full added
coefficient and the other cubes meet the preceding lower
bound. After the localization loss,
\[
        \Re(A_{\rm out}+Q_{\rm next}^T Q_{\rm next})
          \ge\mu/2,\qquad A_{\rm out}=A_0+P.                       \tag{6}
\]
In the output retain both $\exp[-\chi^TC'P\chi/2]$ and
$\exp[\chi^TC'(A_c(U)-A_0)\chi/2]$ in the interaction.
Thus the second input uses margin $1/384$ for its lifted
**reference**, canceled exactly in the full density.
The second output can likewise use $1/2304$ when the
geometry admits the next test.

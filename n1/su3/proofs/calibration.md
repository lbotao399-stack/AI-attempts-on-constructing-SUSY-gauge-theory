# A separated physical mass reading and simultaneous regular domains

OpenAI Codex, 2027-01-01. B08.1, B08.2.1 and B08.2.2.1. The
[all-AP reading](../../research/overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md)
is used with [the new compact residue](torons.md). Parameter selection
here supplies regular domains. Matching them to the renormalization
group trajectory and the local soft operator is a further problem.

## 1. Prescription

Use the trivial-background equal-side [physical law](finite.md),
$N$ a multiple of six, $a=\ell/N$, $\beta>0$ and $0\le m\le1$.
With [the traceless clover and current](ward.md), let
$\chi=G^a\lambda^a$, $T_\mu=\sum_{\nu,a}\gamma_\nu F_{\mu\nu}^a\lambda^a$.
All rows are colour singlets. The probe is $\chi(0)$.
Use the normalized ordered matrices
$H^Y(x)=\langle Y(x)\chi(0)^T\rangle$ and the spin readings
$\ell_1(H)=\operatorname{tr}(CH)$ and
$\ell_2(H)=\operatorname{tr}(C\gamma_4H)$.
Fix a nonnegative smooth $f$ positive inside the ball
$|y-\rho e_4|<\rho/4$ and zero outside, with $\rho\le\ell/4$,
$a\le\rho/16$. Take AP lifts around the origin. Read
\[
 c_i=a^4\sum_x f(ax)\ell_i(H^\chi(x)),\quad
 s_i=a^4\sum_x f(ax)\ell_i(\partial_\mu H^{S_\mu}(x)),\quad
 t_i=a^4\sum_x f(ax)\ell_i(\partial_\mu H^{T_\mu}(x)).
\]
The differences are dimensionless centered differences summed over
all four axes. The enlarged support avoids both the origin and any
cut in this lift. Moving a spin frame requires moving the dual tests
too. No whole-slice sum with an unspecified AP cut is involved.

Solve $s_i+A t_i+M c_i=0$. On the domain
$\delta=c_1 t_2-c_2 t_1\ne0$ the unique solution is
\[
 A=(s_1c_2-s_2c_1)/\delta,\qquad
 M=P/\delta,\quad P=s_2t_1-s_1t_2 .
\]
These are products of independently integrated normalized readings.
The physical reading is $M/a$, since divergence contributes one
additional inverse spacing and common field normalizations cancel.
The intended condition is $M/a\to0$ on the interacting family.
For two distances require both readings on the same family.
The supported variation in ward §4 misses every field and link in
the probe. Writing $b_i$ for the corresponding ordered reading of
$B-2m\chi$ gives exactly $s_i=-2mc_i-b_i$.

At zero mass an invertible background has
$\{D^{-1}-1,\Gamma\}=0$ by GW. At every shifted sink the identity
contact is absent. A singular background contributes zero to the
two-row polynomial by ward §2. Thus the remaining propagator flips
chirality, $G^a$ preserves it and the current matrices reverse it.
Tracing gives $c_1=s_2=t_2=0$, so $\delta=-c_2t_1$ and $P=0$ exactly.
This does not justify deleting singular strata from derivatives.

## 2. Response including the partition

For fixed geometry and a differentiable parameter path define the
even insertion
\[
 R=\frac{\dot\beta}3\sum_p\Re\operatorname{tr}P_p+
       \frac{\dot m}2\lambda^T C(1-D)\lambda .
\]
For every coefficient of a tagged polynomial the response is
\[
 \frac d{du}\langle O\rangle=
   \langle\dot O+RO\rangle-\langle R\rangle\langle O\rangle .
\]
It follows directly by differentiating the finite compact integral.
Differentiate the explicit coefficient of every row, power of spacing,
parameter-dependent test and contact multiplier. If a force is present
differentiate its weighted numerator as in ward §1 before dividing by
the common partition. For $k$ ordered left tags the coefficient has
the sign $(-1)^{k(k-1)/2}$ of finite §4. Odd derivations pass preceding
odd slots with their signs, retaining all repeated positions. The
formula applies before blocking or by differentiating the complete
identities in block §§1–3 and lift §5, including the scalar, mean
and contact exponential. A factor split $e^H e^{-H}$ contributes
both derivatives with opposite signs. No physical inverse occurs.
Higher responses follow by iteration. In particular
\[
 \dot M=(\dot P-M\dot\delta)/\delta,\quad
 \dot P=\dot s_2t_1+s_2\dot t_1-\dot s_1t_2-s_1\dot t_2 ,
\]
and similarly for the two other determinants. The chain rule for
a fitted coordinate requires an actual differentiable path there.
All formulas at $m=0$ use polynomial continuation and the nonzero
denominators on the declared domain.

## 3. Nontrivial functions of the coupling

At each fixed geometry let a superscript circle denote the
$g\downarrow0$ limit after division of a reading by $g^2$.
Primes denote mass derivatives at zero including the normalization.
By torons §4 the colour-contracted clover kernel is exactly $8/3$
times the kernel of the baseline all-AP reading §2, including the
constant $8/(3V)$. The free spin kernel is unchanged, since the
adjoint at a central orbit is eight identical copies with all AP signs.
For a sink matrix $P_s$ and probe bivector $Q_s$ the ordered contraction
inside the spin trace has sign $+P_sD^{-1}Q_s$ after transporting $C$
through the trace. Indeed the raw contraction is
$-P_s D^{-1}C^{-1}Q_s^T$ and $Q_s^TC=-CQ_s$.
The free inverse offsite is the transform of
$Y=-i\gamma\cdot\sin p/(\omega+b-1)$ with
$b=\sum(1-\cos p_\mu)$, $\omega^2=(b-1)^2+\sum\sin^2 p_\mu$.
The derivative is $-Y-Y^2$, where only $-Y^2$ enters $s_2',t_2'$.

Here are details of the uniform comparison used **after** taking
that residue. At physical point $y=ax$, $r=|y|$, $n=y/r$ and
$R_{\mu\nu}=\delta_{\mu\nu}-2n_\mu n_\nu$, the leading infinite-space
kernels in physical units are
\[
 a^{-4}X^{(3)}_{\mu\nu,\rho\sigma}(x)\sim
 \frac{8(R_{\mu\rho}R_{\nu\sigma}-R_{\mu\sigma}R_{\nu\rho})}{\pi^2r^4},
 \quad a^{-3}Y(x)\sim\frac{\gamma\cdot n}{\pi^2r^3},
 \quad a^{-2}(-Y^2)(x)\sim\frac1{\pi^2 r^2}.
\]
The last transform is of the pointwise squared symbol.
For these orders $d=4,3,2$ respectively the errors are the sum of
a smooth term with derivatives $j\le2$ bounded by $C\ell^{-d-j}$
on $r\le\ell/2$ and a term bounded by $C a^2r^{-d-2}$.

To verify the estimates, expand the periodic symbols at zero. The
curl factors of torons (6) have centered phases, so the leading symbol
is eight times the continuum curl Gram matrix divided by $|p|^2$,
with error of order two. The other principal symbols are
$-2i\gamma\cdot p/|p|^2$ and $4/|p|^2$. After smooth cutoff of
these leading parts, remainders have derivatives of order $j$ bounded
by $C_j|p|^{d-2-j}$ through order eight by analytic expansion on
rescaled annuli. On a shell of radius $u$ the normalized mesh sum
therefore costs
$C u^{d+2}\min(1,(u|x|)^{-8})$: use eight summations by parts on
the largest coordinate with step $2\pi/N$. The phase divisor has
modulus at least $4|x_\mu|/N$, and each difference gains
$C/(Nu)$. At the last occupied shells $u\asymp N^{-1}$ the elementary
bound suffices. There are no smaller nonzero mesh points. Summing
dyadically gives $C|x|^{-d-2}$. The removed homogeneous tail on the
infinite momentum mesh obeys the same argument on shells $u\ge1$
with power $d$ instead of $d+2$, giving $O(|x|^{-8})$.
The remaining continuum torus kernels are derivatives of scalar
Green functions. Subtract $1/(4\pi^2r^2)$ before those derivatives.
The local difference solves a constant right-hand-side Laplace
equation (zero for AP), hence is smooth there, with the stated powers
by rescaling. The constant commutator term has precisely the permitted
$\ell^{-4}$ size. This proves the bounds on the ball and its shifted
neighbours without any estimate uniform in $g$ on growing boxes.

For the leading tensors the reflected plane bivector is
$(\gamma\cdot n)Q_s(\gamma\cdot n)$.
Writing $N_s=\gamma\cdot n$, the spin matrices for $\chi,T_\mu,S_\mu$
at zero mass in units $1/(\pi^4r^7)$ are respectively
$-48N_s,-24\gamma_\mu N_s,0$.
For the scalar derivative kernel the corresponding matrices in units
$1/(\pi^4r^6)$ are $0,8(4n_\mu N_s-\gamma_\mu),
-16(4n_\mu N_s-\gamma_\mu)$.
These follow by $\sum_{r<s}(\gamma_r\gamma_s)^2=-6$,
$\sum_{r<s}\gamma_r\gamma_s\gamma_\mu\gamma_r\gamma_s=0$,
$\sum_{\nu\ne\mu}\gamma_\nu N_s\gamma_\mu\gamma_\nu N_s=
4n_\mu N_s-\gamma_\mu$ and $S_\mu=\gamma_\mu\chi-2T_\mu$.
For example the $T_\mu$ vector product sums
$8\gamma_\nu\gamma_\mu\gamma_\nu N_s$ over $\nu\ne\mu$.

Take the traces and differences before integrating the weight.
Put $\epsilon=(r/\ell)^2+a/r$. For the site integrands the result is
\[
\begin{array}{ll}
 a^{-7}c_2^\circ=-192 y_4/(\pi^4r^8)+O(\epsilon r^{-7}),&
 a^{-8}t_1^\circ=384/(\pi^4r^8)+O(\epsilon r^{-8}),\\
 a^{-7}(s_2')^\circ=384 y_4/(\pi^4r^8)+O(\epsilon r^{-7}),&
 a^{-8}s_1^\circ=O(\epsilon r^{-8}),\qquad
 a^{-7}(t_2')^\circ=O(r^{-7}).
\end{array}
\]
Indeed $\sum\partial_\mu(y_\mu r^{-8})=-4r^{-8}$ and
$\sum\partial_\mu(4y_\mu\gamma\cdot y\,r^{-8}-\gamma_\mu r^{-6})
=-6\gamma\cdot y\,r^{-8}$. The nonsmooth error loses at most $1/a$
in the physical difference. On the ball $y_4\ge3\rho/4$,
$3\rho/4\le r\le5\rho/4$. Thus for sufficiently small $\rho/\ell$
and $a/\rho$, integration against $a^4 f$ preserves the strict
signs $c_2^\circ<0$, $t_1^\circ>0$, and
$(s_2')^\circ t_1^\circ-s_1^\circ(t_2')^\circ>0$.
The inequalities are strict for any weight of positive sampled sum.
These constants pertain to the residue, **not** to the interacting
slope at finite coupling.

## 4. Simultaneous selection and absolute bounds

For clarity choose fixed length units and $\rho=1,2$ with one bump
per ball as in §1. Use the countable lattice schedule $\ell=3^k$,
$a=1/(6\cdot3^j)$ for positive integers $j,k$ in the sufficiently
large tails of §3. Equivalently, admit those boxes meeting the
geometrical inequalities of §1 where the three strict residue tests
above pass at both distances. This includes a full rectangular tail.
It is possible to enumerate just such boxes by dovetailing finite
strict tests of the explicit Fourier sums. Use the bump
$b(16|y-\rho e_4|^2/\rho^2)$ from finite §1. The tests require no
unknown finite-coupling constants.

For each box use $\beta_{jk}(t)=b_{jk}+t$, $1\le t\le2$, with any
prescribed computable positive offsets, for example
$b_{jk}=108\log(1/a)/(16\pi^2)$. This example fixes the leading
logarithmic scale only. It prescribes no output coupling. The same
selection works for any supplied nonconstant computable real analytic
family with computable local continuity bounds and positive image.
The unnormalized partition and row integrals are entire in $\beta$
and polynomial in $m$ by the finite integral. Write $D_0=Z_m^2\delta$,
$P_0=Z_m^2 P$ for the two entire determinants (the subscript here
denotes use of raw integrals). At $m=0$ the three functions
$Z_m c_2,Z_m t_1,\partial_m P_0$ are nontrivial by §3, using
$P(0)=0$. Exclude their isolated zeros in $t$ for each distance
and box. The complement has full measure. Every remaining *single*
$t$ gives a strictly regular physical root with nonzero slope at
all admitted cutoffs. No $t$ is chosen afresh at a different cutoff.

Here is a terminating construction of absolute lower bounds as well.
At stage $i$ of an enumeration without repetition, within the preceding
closed rational interval of $t$ choose a closed rational interval of
positive length at most $2^{-i}$ in its interior. Simultaneously find
a rational $0<h_i<1$, $0<r_i\le1$ and integer $K_i\ge1$ such that
on the interval for **both** readings and the complex disk $|m|\le r_i$,
\[
 |Z_m|,\ |D_0|,\ |\partial_m P_0|\ge h_i,\qquad
 |Z_m|,\ |D_0|,\ |P_0|,\ |\partial_m P_0|\le K_i . \tag{3}
\]
Include first and second derivatives in the upper bounds. Search all
rational candidates and precisions in parallel. Strict slack exists
at a point by discreteness and continuity, then on an interval and
disk by compactness. Validated interval integration suffices to certify
strict slack, as detailed below. Thus the nested point is computable
and supplies at the $i$th regulator the explicit absolute lower bounds
$|\delta|\ge h_i/K_i^2$ on the disk and $|M'(0)|\ge h_i/K_i$.
Here $M'(0)=\partial_mP_0(0)/D_0(0)$. The relative logarithmic
responses of $Z_m,D_0$ are at most $K_i/h_i$ per parameter and that
of $\delta$ at most $3K_i/h_i$. The cost is allowed to depend on
the enumeration index. These are algorithmic bounds without an
efficiency guarantee.

For the integration assertion one concrete Haar parametrization is
to take a $3\times3$ independent standard complex Gaussian matrix,
orthonormalize columns in order with positive real diagonal convention,
and multiply the last column of the unitary result by its inverse
determinant. Left invariance of the Gaussian and equivariance under
SU(3) give probability Haar. Use independent copies for links, the
convolution integrals and products of original readings. Truncate the
real Gaussian coordinates to a rational cube with a standard Gaussian
tail bound times the uniform integrand bound. On this cube enclose
Gram–Schmidt and the integrands by refining rational rectangles.
Where a denominator may vanish use the global bound. The singular
matrix locus has Gaussian measure zero by the nonzero determinant
polynomial. A face certified beyond the closed $1/120$ HS cap gives
zero weighted integrand (the two bumps cannot both contribute).
Otherwise use the wider $1/100$ kernel-gap chart when certified, and
the global bound on unresolved boxes. These overlapping tests cover
all nonsingular parameter points under refinement. The flat bump is
enclosed directly by monotonicity through its boundary, and the sign
by the uniformly convergent series of finite §2 on the wider chart.
A global bound is obtained by $|W|\le e^{6V|\beta|}$, replacing
$D_m$ by its norm bound $1+2|m|$, bounding every Pfaffian minor by
the corresponding power via its determinant, and summing finitely
many row products. Parameter derivatives follow by the product rule
or Cauchy on a larger parameter disk. Thus errors on unresolved boxes
vanish by dominated convergence. For the complex mass disk use a
finite covering of the disk by rectangles, allowing a shrinking
outer excess, and refine the real parameter as well. Uniform
continuity on each compact nonsingular part permits interval enclosures
with arbitrarily small excess. This proves termination with slack.

The same finite estimates, or the ordered polynomial bound with
the factor $1/h_i$, control each additional source coefficient,
including contacts and its parameter derivatives. The radius in (3)
is independent of the test list because only the common denominators
need exclusion. This does not bound arbitrary nonanalytic external
test dependence. Nor does it show the possibly very small $r_i,h_i$
suffice for the final selected continuum trajectory, a positive
residual schedule, or a physical running-coupling condition.

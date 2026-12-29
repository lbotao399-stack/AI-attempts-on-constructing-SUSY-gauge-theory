# A chiral trace of the normalized Hessian reads the absolute Ward flux

## 1. The finite experiment

Use the selected massless SU(2) adjoint Majorana half overlap on A with
four antiperiodic spin axes, periodic links, trivial imposed center, zero
angle, positive exponent and the original orientation. Keep every
saturation and one integrated vacuum divisor $Z>0$. Write $[X]$
for the undivided integral and $\omega(X)=[X]/Z$. The profiles and
currents have the physical normalization of the original theory.
For the fixed-box energy comparison §4 uses the actual box vectors
of Vacuum, carried through Matching (2). The four-space current
is the one of Matrix (1)–(3), including the channel factors of Pair. In particular the difference
between the full current and the original rescaled clover row contains
the entire gamma trace component with coefficient one. A vanishing bare
mixing coefficient does not justify deleting it.

The source pins in SOURCES.tsv identify Matrix, Pair and the other
short titles below at the same revision. Thermal source formulas are used
only for local algebra whose transfer is specified by AP Common, Transfer
and Marked. The finite part of the argument uses the ordinary fine
source at $b=1$, with mean the original $\lambda$ and zero block
noise. There is no fixed positive physical width in this extraction.
All claims about a fixed positive width are stated separately in §8.

Choose an ordered pair of opposite input chiralities. The active
current comes first. In the fixed spin basis of Measure write
$i=(x,c)$ for a microscopic site and adjoint color, and $p_i,q_i$
for its two active coordinates in increasing spin order. Put
$s=(C^{-1})_{p_i q_i}$, equal to $+1$ for input spins 1,2 and
$-1$ for 3,4. Thus $s^2=1$. The spin label refers to the gluino
inside the current. The gamma matrices in the vector-spinor row reverse this
input chirality by Supercurrent (7) and Matrix (1).

Use the original pair with no elementary, equation or auxiliary
spectators. The only added sources are ordinary raw tags paired with
the original fine field. In particular there is no centering between a
probe and the current. For separated profiles use the unchanged product.
For overlapping profiles use the direct microscopic pair of Marked (7)
and Joint §2. Its field-order insertion has the form
$$
 T=\sum_{j,b} L_{jb}\lambda_{jb}Y_{jb}+w_{12}=P+w_{12}.
 \tag{1}
$$
Here $b=0,1$ denotes active spin. Products with the same active slot
can be added by linearity. The first term includes the full clover
product and **minus** the local bilinear. Each $Y$ is linear in the
opposite chirality. Both it and $L$ can contain gauge-dependent
coefficients. For the clover product use the actual row of Marked (5)
for $L$ and the whole other current for $Y$. For the bilinear use
Local (1), putting the active letter first with its permutation sign.
The pair has charge zero modulo four, so a two-letter block has one
letter of each chirality by AP Common (Q). There is no internal
same-chirality contraction in either term. Here $w_{12}$ is the
prescribed number, including the scalar translation correction. It
vanishes on separated supports. One may also use the raw product alone
at finite cutoff.

The microscopic source-order coefficient is $-T$. Formula (1)
describes the direct microscopic prescription. The general splitting
algorithm need not equal it at a finite cutoff on an overlap.
Prescription §5 and Original Ward §4 compare **completed** pairs in
their common domain. Their further six-test correction contains two
equation sources and is zero in this read.

## 2. The trace formula

In the same integrated generating polynomial put two independent odd
current marks $\tau_1,\tau_2$ on the left and use the full column
of left fine sources $\eta$. With $P=O_1O_2-O_{12}$ the polynomial
is explicitly
$$
 Z(\eta;\tau)=\left[\exp\left\{\eta^T\lambda+
       \tau_1 O_1+\tau_2 O_2+\tau_1\tau_2(O_{12}-w_{12})\right\}\right].
$$
There is no cross-chirality fine contact to add in Marked (7).
Define
$$
 W=\log Z(\eta;\tau)-\log Z(0;\tau),\qquad
 U_i=[\eta_{p_i}\eta_{q_i}\tau_1\tau_2]W .
$$
Square brackets with a source monomial denote coefficient extraction.
The physical currents are gauge singlets. Each coefficient of the
one-source numerator at $\eta=0$ is a single adjoint vector fixed
by all color rotations at its root, hence zero. This follows already
by two independent half-turns. It also holds with the numerical and
bilinear blocks, since the full contracted block is invariant. Fermion
parity removes odd degrees. This argument applies after summing colors,
and does not require invariance of an individual summand in (1).

**Finite theorem.** In field order, with $P_i=\sum_b L_{ib}\lambda_{ib}Y_{ib}$,
$$
 \boxed{\quad sU_i=\omega(P_i),\qquad
 \sum_i s U_i+w_{12}=\omega(T).\quad}
 \tag{2}
$$
Thus a mixed derivative of the normalized logarithm, at positive
ordinary source degree two, retains the entire bilinear part. In
particular a formal multiplicative factor with freely chosen marked
coefficient does not describe the separated microscopic pair.

**Proof.** Put $M_{jbr}=[L_{jb}\lambda_{jr}Y_{jb}]$ and
$Q_{ijb}=[p_i q_i L_{jb}\lambda_{jb}Y_{jb}]$, with the letters
in the displayed order. For these four slots center the raw generating
polynomial by multiplication by
$\exp(-\theta^TC^{-1}\theta/2)$ before extracting coefficients.
The three active and one opposite slots give charge difference
$\pm2$. The centered coefficient vanishes by the axial quarter
turn. At fixed links this is Onsite Axial with index a multiple of four
by AP Common (Q) and Transfer §3.5. It holds as a polynomial even with
zero vacuum Pfaffian, so one may weight by the actual clovers and then
integrate. No link-wise covariance division has occurred.

Write $c_{pr}=(C^{-1})_{p_i,\lambda_{jb}}$, and similarly for
$q$. Only the first three tags can contract, so the contact
exponential terminates after its linear term in the quadratic form.
The three pairings of tags 01, 02, 12 with the remaining pair have
signs $+,-,+$. The raw two-letter sign is negative. Consequently
$$
 0=Q_{ijb}+sM_{jbb}
       -c_{pr}[L_{jb}q_iY_{jb}]
       +c_{qr}[L_{jb}p_iY_{jb}].
$$
The last two terms vanish unless $i=j$. For $i=j$ their sum is
$-sM_{jbb}$ for either spin. Therefore
$$
 \sum_{j,b}Q_{ijb}+s[P]=s[P_i]. \tag{3}
$$
For a repeated row the raw four-letter product is indeed zero. The
identity still uses distinct tags and the same sign.

Now restrict the ordinary source to the two probes, in tag order
$p,q,\tau_1,\tau_2$. With $w=Zw_{12}$, the scalar, probe pair,
mark pair and top coefficients are respectively
$$
 Z,\quad sZ,\quad -([P]+w),\quad \sum_{j,b}Q_{ijb}-s w .
$$
The second uses the centered two-letter axial zero. The last uses
$(-1)^{4\cdot3/2}=+1$ and the sign of the numerical counterterm.
The other quadratic coefficients vanish by color. Dividing by the
marked scalar leaves $1+\eta_p\eta_q(s+U_i\tau_1\tau_2)$, whose
augmentation squares to zero. Multiplying back gives
$$
 Z U_i-s([P]+w)=\sum_{j,b}Q_{ijb}-s w .
$$
Equation (3) proves (2). The cancellation of $w$ is exact, so the
numerical prescription has to be supplied once for a general overlap.
Products (8) and Translations (5) specify it. A deterministic scalar
exponent depending only on the marks cancels from the normalized
logarithm in every degree.
This does not permit a change of the registered prescription.

## 3. Which Hessian is measured

Use the row-of-mean convention of Double Current (9)–(12). Let
$A+\tau_1\tau_2 U$ be the Jacobian of $\partial^L_\eta W$
at zero fine sources, and $B+\tau_1\tau_2 V$ the Jacobian of
$\partial^L_\varphi\Gamma=\eta$ at zero classical field.
In particular $U_{p_iq_i}=U_i$. The mean at zero ordinary sources
vanishes for every mark coefficient by the color argument. Hence its
inverse at zero classical field is identically zero. Parity excludes
single-mark terms in these Jacobians. The unmarked inverse exists by
Amputation (7)–(9) at $b=1$ and its AP extension in Marked §1.
The nilpotent coefficient equations are exactly
$$
 AB=BA=1,\qquad BU+VA=0,\qquad U=-AVA. \tag{4}
$$
The matrix products use the *full* ordinary column. The observed
entries in (2) can therefore be taken as $-s(AVA)_{p_iq_i}$.
If only two probes are desired, set all other **sources** to zero
before transforming. For $k=s+U_i\tau_1\tau_2$, the two-source
logarithm is $k\eta_p\eta_q$ and the classical quadratic coefficient
is $-1/k$. Its marked coefficient is $U_i/s^2=U_i$.
Projection after a full inversion is in general a different operation.
Here no extra singlet variables have been transformed.

### 3.1. A special simplification in the original fine frame

Now keep **untransported** coordinates and zero tilt. We claim
$$
 A=C^{-1},\quad B=C,\qquad
 U_{p_iq_j}=V_{p_jq_i}=\mathbf1_{i=j}U_i . \tag{4a}
$$
Different sites admit independent adjoint rotations. At the
same site two different colors can be given opposite signs by a
half-turn. It follows that both $A$ and $U$ vanish between
different site-color labels. This argument uses gauge invariance of
the complete marked polynomial and its divisor.

For the unmarked matrix invert all four coordinates about the site
under consideration. On the spin cover the map is $y\mapsto2x-y$,
with spin lift $\mathrm{chir}$ up to sign. This preserves each AP
character since it inverts the period shift. A seam sign on two fields
at the same site squares to one. For completeness, the covariant
forward and backward shifts interchange under pullback of the links.
The Wilson sum is unchanged and the Wilson difference changes sign,
compensated by conjugating each gamma matrix by $\mathrm{chir}$.
The Hermitian kernel and its polarity therefore intertwine. The lift
preserves $C$, the site spin determinant is one and a permutation
of twelve-coordinate site blocks has positive sign. Haar measure and
the central inversion-even plaquette weight are unchanged. See Gauge,
Spin lifts, Measure, Box (5) and AP hierarchy §4. Only the microscopic law
is involved here. No covariance of the marked profiles under this
inversion is used.

The two opposite-chirality components of an unmarked same-site pair
thus have product expectation zero. The same-chirality part equals
the contact by the two-letter selection in §2. This proves the first
two claims in (4a). It proves also that the expectation of each
opposite-chirality local bilinear summand in (1) vanishes in this
vacuum, even on an overlap. This last simplification is about its
one-point function. It does not remove the term in a marked exponent
with further differentiations.

Finally row $p_i$ of $A$ has sole entry $s$ at $q_i$,
and column $q_j$ has sole entry $s$ at $p_j$. By (4) and
skewness of $V$, $U_{p_iq_j}=-s^2 V_{q_i p_j}=V_{p_jq_i}$.
This proves (4a). For any two coefficient arrays $l,r$,
$$
 s\sum_{i,j} l_i r_j V_{p_iq_j}
       =\sum_i l_i r_i\,\omega(P_i). \tag{4b}
$$
This is one bilinear evaluation in the **full** classical field
space, with no complex conjugation. Set $l=1$ and $r$ equal to
the desired weight. These are coordinate directions on a fixed set
of site representatives. They do not define a constant AP section.
Even a weight of sum zero is admissible since the inverse was taken
first on the full space. The corresponding restricted source problem
with those two directions would have unmarked coefficient
$s\sum_i l_i r_i=0$ and no inverse. Equation (4a) need not hold
in a common-anchor frame or with an inversion-breaking tilt.

## 4. The absolute plateau and the selected vacuum

Use the [source register for the energy argument](../Energy/SOURCES.tsv). The [two-interval calculation](../Energy/README.md) gives the measure restrictions needed for the selection.

**Claim.** Use the two raw fine probes of §§1–3, the original untransported, untilted A law and the full reflected conserved current pair specified below. At every retained period the finite weighted Hessian sum on the cutoff tail equals the separated two-current expectation in field order, with no subtraction of the mean of the pair. Its cutoff limit is $m_i t$. For a fixed admissible depth sequence, almost every displacement in $I'=[C_1,R_x/8]$ admits a further common selection on which its subsequent period limit is zero. This last assertion uses the independent energy result of Vacuum. The equality of the two oriented fluxes alone leaves their common value undetermined.

### The finite representatives and the test

Index the periods by $d_i=3^i$ and put $\mathcal V_i=d_i^4$. Take the old unit reference vector for the plus-output $J$ of Supercurrent, Theorem 3, with phases chosen for $u_{d,N}\to u_d\to u_\infty$. Use its reflected conjugate for the minus-output $\bar J$, with the spin and vector reflection factors of Charges §2. This is the pair of Algebra (7), (23), Box §1 and Vacuum (8), (10). Norm one in the two channels separately would still allow the replacement $\bar J\mapsto-\bar J$, reversing both the mixed flux and the translation coefficient. The reflected choice is needed for the convention $a_i>0$. Here $a_i$ is the coefficient of translation **after** the cutoff limit in the box. The spacing is $a_N$. A translation coefficient read at finite cutoff can even be complex. Passing instead to the pair rescaled by $a_i^{-1/2}$ would divide the flux number by $a_i$.

At one common microscopic spacing and numerical coupling, let $C^1,C^2$ be the singleton matrices of Matching (1), in the indicated reading coordinates per physical volume. Use
$$
             U^{\rm cmp}=(C^2)^{-1}C^1,\qquad C^2U^{\rm cmp}v=C^1v
$$
on **each** old vector, including its coordinate conversion. Denote the resulting cutoff fields by $\widehat{\bar J},\widehat J$. This identity concerns single stencils, hence also their separated product. No identification of different overlap prescriptions at finite cutoff is needed. Older fields, Theorem 2 and Pair §5 identify their four-space images with the corresponding $\kappa J^u$ in each channel. They give no warrant to replace the hatted vectors in the fixed-period ratio argument by independently chosen $\kappa J_N^{u_N}$. Retain the whole current $J^\sharp+J^\flat$. Regulator parts, Theorem 3 shows that neither part is conserved separately.

Take $f,g\in C_c^\infty$ in one lift with a fixed margin to its seams, $f=1$ near $\operatorname{supp}g$. Discard the finitely many small periods if necessary. Choose $\int g=1$ and indices $\nu,\alpha,\dot\alpha$ for which
$$
      t=t^\nu_{\alpha\dot\alpha}\int g\ne0,\qquad
      t^\nu_{\alpha\dot\alpha}=(\gamma_\nu C^{-1})_{\alpha\dot\alpha}.
$$
Such an entry exists by Algebra (3). Let $D_\mu^N f(x)=(f(x+a_N e_\mu)-f(x-a_N e_\mu))/(2a_N)$. Its support is contained in the closed $a_N$-neighborhood of $\operatorname{supp}df$. The latter support has a fixed positive distance from $\operatorname{supp}g$. The integral Taylor remainder gives, for each fixed $k$,
$$
 \|D_\mu^N f-\partial_\mu f\|_{C^k}
 \le (a_N^2/6)\|\partial_\mu^3 f\|_{C^k}.
$$
These statements apply on the chosen lift and to the spin-signed extensions. In particular the actual differentiated test and the spectator are separated uniformly on the tail.

For the first mark use the dotted current with component $\mu$ on a compact smooth profile $\xi$ equal to one on a fixed enlarged collar of $\operatorname{supp}df$. It may also overlap $g$. Put the undotted current with component $\nu$ on $g$. Use the direct registered pair throughout. Let $V^{\mu,\nu}$ be the coefficient of $\tau_1\tau_2$ in the full classical Hessian at zero ordinary field for these marks. Write $j=(z,c)$ for lattice site and color, $x_j=a_N z$ for its physical position, and $p_j,q_j$ for the increasing input spin pair of the first mark, so $s=(C^{-1})_{p_jq_j}=+1$ here. Then
$$
\begin{split}
 H_{i,N}
 &=\sum_{\mu,j} D_\mu^N f(x_j)\,s V^{\mu,\nu}_{p_jq_j}\\
 &=\sum_\mu\omega_{d_i,N}\big(
    \widehat{\bar J}_{\mu\dot\alpha}(D_\mu^N f)
    \widehat J_{\nu\alpha}(g)\big).
\end{split}
$$
Indeed (4b) reweights the active letter. The local bilinear in Local (1) has the factor $\xi(x)g(x)$ with no profile derivative, so each weighted term is zero. A numerical mark exponent has already canceled in the normalized logarithm. In the newly separated product all diagonal jets vanish. This argument never differentiates a counterterm of the initial overlap. Equivalently use the differentiated profile on the first mark from the start and sum the entries without an extra weight.

This is the positive derivative convention of Algebra (23). The microscopic divergence in Regulator parts (1) has a minus sign, as does the ordered pair of **left sources** relative to field order. Neither sign should be appended to this expression.

### The two limits and the common flux number

The bounded matrices of Matching (6), the fixed-period bound of Limits (1) and the displayed Taylor estimate allow replacement of $D^N f$ by $df$ after the sum. The box versions of Supercurrent and Algebra in Box §1, with the uncentered normalization of Vacuum (10), give
$$
               \lim_N H_{i,N}=m_i t .\tag{5}
$$
Action (3) applies when the **support of the undifferentiated test** misses the other word. It gives independence under a difference of two plateaux. In Action (4)–(5) the connected expectation against the empty word is identically zero for every flux. The absolute number comes from Algebra (23) and Vacuum (10). In four-space Pair, Theorem 1 leaves $m t$ on this test after taking the vacuum expectation. The stress has mean zero, improvements have derivative form and the movable bilinear has zero profile. The term $n(f\otimes g)$ is precisely the surviving number. This reasoning does not invoke the zero-energy hypothesis of Forward Cone.

For the common translation-invariant relative distribution $G_{\mu\nu}$ of Algebra (23a), write $D^L_\nu(h)=\sum_\mu G_{\mu\nu}(\partial_\mu h)$ and $D^R_\mu(h)=\sum_\nu G_{\mu\nu}(\partial_\nu h)$. The right orientation has a minus from fermion exchange and one from differentiating in $y$ at $z=x-y$. Commuting the two test derivatives on $z_\nu\chi(z)$, with this $\nu$ fixed and $\chi=1$ near zero, gives
$$
 D^L_\nu(\chi)-D^R_\nu(\chi)
 =\sum_\mu D^R_\mu(z_\nu\partial_\mu\chi)
  -\sum_\lambda D^L_\lambda(z_\nu\partial_\lambda\chi)=0 .
$$
Both terms on the right test away from zero. Thus $m=\widetilde m$. This uses one relative distribution of the same physical limit. Nothing here forces the common coefficient to vanish.

For the absolute determination take the **same-period** P of Vacuum §1 on the lattice of A with its numerical bare coupling at $(i,N,\delta)$. Spin is periodic, with two anticommuting gauge transitions and only $b_{12}=1$. The singlet test $1-f$ is allowed in P and forbidden in A. The fixed smaller auxiliary P in Gap Application §1 serves a separate comparison and cannot replace the P in this ratio.

Use A's waves, scalars and field coefficients also in P. The P insertion functional $w_P$ is divided by $\mathcal Z_A$, so its limiting empty value is $r_i=\lim_N\mathcal Z_P/\mathcal Z_A$. With $\mathfrak D=w_P-r_i\omega_i$, the periodic complement and the A plateau on a partition of unity contribute $-r_i m_i\,\mathcal V_i t^\nu_{\alpha\dot\alpha}$ to the comparison in Vacuum (12). The four independent spin matrices then give $\mathfrak D(\Theta_{\nu\rho}(1))=r_i e_i\mathcal V_i\delta_{\nu\rho}$. The derivative in Vacuum (13) is minus the trace of this last tensor times $\varkappa_i$. Thus
$$
 e_i=-m_i/a_i,\qquad
 \partial_\delta r_i=-4\varkappa_i\mathcal V_i e_i r_i,\qquad
 a_i t\,\partial_\delta r_i
    =4\varkappa_i\mathcal V_i r_i\,\lim_N H_{i,N}.\tag{6}
$$
The last identity requires no division by $r_i$. Here $\varkappa_i=(\pi^2/3)\beta'_\infty$ is the positive derivative factor of Vacuum (13), distinct from the current factors $\kappa$. The independent determination of $e_i$ under refinement uses $D_i>0,\ r_i>0$ and the fixed analytic limits of $D,D^P,\beta'$. This derivative formula is a cutoff-limit identity. Neither the derivative formula alone nor Sign (14), $m\le0$ in four-space, proves $m=0$. The estimates allow signed finite-box energies.

Make the selections in this order.

1. Fix the old $N_j$ before $\delta$, retaining the analytic limits in Vacuum §5 for each $i$ and all shifts $N_j+\ell K$, $\ell\ge0$. Shift zero supplies the physical energy. Other shifts enter the volume recursion.
2. Use Vacuum (23) to fix an increasing $i_n$ with $\int_{I'}|e_{i_n}^{[0]}|\le2^{-n}$. Summability gives almost everywhere convergence to zero. On **these same** $i_n$, Fatou and Lemma 6(a) give a finite lower limit of the deficits almost everywhere. Exclude also the exceptional sets of the original construction for this prescribed sequence and the countable collection of finite-period zero sets. Now fix a remaining $\delta$ and take its bounded-deficit subsequence.
3. Use Symmetry, Proposition 1 and §6, Common (1), (4), and Gap Application §1. The old depth $N_1$ and the increasing-schedule depth $N_2$ need not be the same integer. Their microscopic spacing and numerical bare coupling coincide exactly. Only refine the original selected depths and periods. The shift-zero $e_i$ persists by Vacuum §5 on the nonzero denominators. Keep common refinements for the fields, both orientations and tests. Take the cutoff limits at each retained period first and only then extract from those limits in the periods.

By Vacuum, Lemma 7 and Theorem 1, $m_i\to m,\ a_i\to a>0$ on this final sequence. Hence
$$
 \lim_i\lim_N H_{i,N}=\lim_i(-a_i e_i)t=0,\qquad
 m=\widetilde m=0 .
$$
Algebra (23) and Vacuum, Corollary 1(a) also give zero for the associated top-component numbers through $rN=-4m,\ \bar r\widetilde N=-4\widetilde m$, where the nonzero multiplet coefficients $r,\bar r$ are unrelated to the ratios $r_i$. The quantifiers are those of the selected construction. There is no conclusion for an arbitrary prescribed coupling, a simultaneous depth-volume limit, a vacuum vector annihilated by global charges, or a mass gap.
## 5. How a nonzero sum survives vanishing fine entries

Here take two fixed separated normalized current components with
profiles $f,g$, no other observations and zero tilt. Suppress spin
indices. Let $a=a_N$ through §7. Write $K_N(x,y)$
for the actual field-order kernel on the sites, including all
normalizations and both site weights, with the profiles removed.
Put $u_{x,c}=sU_{x,c}$ for the signed entries of §2. By (2),
$$
 3u_{x,c}=f(x)\sum_y K_N(x,y)g(y).
$$
Indeed the three color contributions are equal under the adjoint
rotations permuting the axes, with the same sign on both factors at
the active color. All other color labels have already been contracted.

Choose a smooth compact center bump $b$ of integral one such that
$\sum_{k\in\mathbb Z^4}b(z+a_0 k)=a_0^{-4}$.
For example convolve the indicator of a half-open cube of side
$a_0$, divided by its volume, with a compact smooth probability
density. Translation of the cube permits any convenient center.
For $M=a_0/a$ the $M^4$ lattice cosets give
$a^4\sum_z b(z)=1$ exactly. Use a chart large enough for the
compact supports below, discarding finitely many small periods if
necessary. Define the ordinary joint test
$$
 \Psi_x(z,y)=f(x)b(z)g(y-z+x).
$$
It is zero or separated from the diagonal by the fixed gap between
the profiles. Its support in $(z,y)$ stays in one compact box
as $x$ ranges over the support of $f$. The discrete change of
variables from $(x,y')$ to $(z,y'+z-x)$ gives
$$
 \boxed{\quad 3u_{x,c}=a^4 F_{d,N}(x),\quad
 F_{d,N}(x)=\omega_{d,N}(T_N(\bar J J)(\Psi_x)).\quad} \tag{7}
$$
For general components use the indicated ordered pair in place of
$\bar J J$. Each summand at center $z$ is the same translated
row by Translations (3). The spin signs on a crossed boundary move
with the lifted profiles. On large boxes the entire calculation
can use a single seam-free lift. All pair scalar and field blocks
vanish on the separated joint test by diagonal support. There is no
assumption of continuous translations at the cutoff and no motion of
an anchored measured grid.

Joint Limits §5 and Joint Volume (3)–(4) bound $F_{d,N}$
uniformly at fixed period on the selected tail. For the two
dimension-7/2 currents one may take $D=5,m=10,r=30$ in those
estimates. The current vectors in the fixed reference basis stay bounded and
converge by Matrix §2. For every fixed derivative in $x$, the corresponding
tests form a compact family in this joint seminorm. Finite nets and
the common bound upgrade convergence for fixed tests to uniform
convergence in $x$, first at fixed period, then on the cutoff
limits in the volume. The same reasoning works with convergent
reflected profiles. Hence there are smooth functions $F_d,F_\infty$
with these iterated limits. This is a statement about one tested leg.
No pointwise estimate on a doubly unsmeared kernel has been assumed.
By Forward Cone (1) and Translations §3 one may change variables
in the smooth separated current kernel and use translation invariance and $\int b=1$ to identify
$F_\infty(x)=f(x)\int G_\infty(x,y)g(y)\,dy$.

Here is a nonzero witness within the original physical conditions.
Take the reflected pair of Original Exchange §1 at its one fixed
interior level, using its sharp projection. Generation (2) realizes
$(F_{12}+\sigma F_{34})\cdot X_\alpha$ as that linear combination
of original components. Reflection exchanges chiralities. Matching
(3) gives $12/(\pi^4r^7)$ times the identity on the 24 stencils,
and this vector has squared norm two. The limiting narrow-bump
comparison matrix therefore has diagonal entries proportional to
$2^{-7},4^{-7}$ and determinant proportional to
$8^{-7}-9^{-7}>0$. Fix small positive bump radii first, then
take a sufficiently large **fixed** level using Short (9),(32).
The common positive multiplier in Original Exchange (2) preserves
the strict separation between the two diagonal entries. Thus in
addition to Original Exchange (1) we can insist on
$G_{11}>G_{22}>0$ on the actual reflected pairs. This uses a physical projected
current with prescribed factors, without asserting conservation of
the sharp projection by itself.
At every sufficiently large selected period, the fixed-period
limits $G_{11,d},G_{22,d}$ and their difference are nonzero by
convergence. Write $G_d=G_{11,d}$ for the next estimates.
No finite-cutoff positivity is needed.

At each such fixed period, (7) implies
$$
 \max_{x,c}|u_{x,c}|=O_d(a^4),\qquad
 \sum_{x,c}|u_{x,c}|^2=O_d(a^4),\qquad
 \sum_{x,c}u_{x,c}\longrightarrow G_d\ne0 .
$$
There are at most $C a^{-4}$ active coordinates. The triangle and
Cauchy–Schwarz inequalities give matching lower orders for the maximum
and counting ℓ² norm. More precisely, Riemann sums in (7) give for
$1\le p<\infty$
$$
 a^{-4(p-1)}\sum_{x,c}|u_{x,c}|^p
 \longrightarrow 3^{1-p}\int |F_d(x)|^p\,dx .
$$
The right side is positive since $\int F_d=G_d$.
Any unweighted subsum over $o(a^{-4})$ entries tends to zero,
even for adaptive sets. A map recovering the full sum from this
specific array and sending zero to zero must have Lipschitz constant
at least of order $a^{-2}$ in counting ℓ². The sum itself has this
order of norm. This rules out replacing the trace by entrywise or
unweighted ℓ² convergence. It does not rule out quadrature with
rescaling or the actual zero of the selected **plateau**.

In (4a) the corresponding same-chirality probe block of $sV$ is diagonal. Its
Schatten norms are thus the counting norms just calculated. A
bilinear evaluation (4b) has absolute value at most
$\max_i |u_i|\|l\|_2\|r\|_2$. To recover the nonzero limiting
pair with a single evaluation the product of the two norms must
be at least of order $a^{-4}$. The two indicator directions on
the active support attain this order. This distinguishes the
number of directions from the size of the directions.

## 6. The two-mark coefficient of the entire fine Hessian

Keep the untransported vacuum of §3.1 and the two separated current
marks of §5. At each sufficiently large selected **fixed** period,
with the original physical suppliers including Running,
$$
 \boxed{\quad
 \|U\|_{\mathrm{op}}=\|V\|_{\mathrm{op}}=O_d(a^3),\qquad
 \|U\|_{\mathrm F}=\|V\|_{\mathrm F}=O_d(a).\quad} \tag{8}
$$
Here $\mathrm F$ counts the squares of the moduli of *all* matrix
entries, followed by a square root. These are the full coefficients of
$\tau_1\tau_2$ at zero ordinary fields. The unmarked inverse and
its higher ordinary derivatives are different quantities.

**Reduction to one physical bilinear.** The only remaining blocks
of $U$ are on one site and color. Each of the two same-chirality
blocks has the bound of §5, exchanging the two current labels and
using skewness when necessary. For two opposite probe spins $p,r$
at the same site and color, order them so $p$ has the first
current's input chirality. Use the coefficient in that tag order.
The unmarked pair is zero by (4a). Color removes both mixed
single-mark terms. Consequently
$$
 U_{p r}=\omega(\lambda_p\lambda_r O_1 O_2).
$$
In this display $p,r$ include the site and color. The fully centered
four-letter expectation is **equal** to this raw expectation.
Indeed expand both currents, keeping their link weights outside each
finite spin integral. In slot order $0,1,2,3$ the only possible
contacts are $02$ and $13$, of values $c,e$. Their product
vanishes since simultaneous hits require both profiles at the probe
site. If $z$ denotes the vacuum coefficient of this summand, its raw
two-tag coefficients are $cz,ez$ by the same-chirality selection,
including on singular fields. The centering exponential has quadratic
coefficients $-c,-e$ and top coefficient $-ce$. The change of top
is $-cez+cez+ecz=cez=0$ by separation. This proves the equality before division.

After summing colors, the first two slots are therefore exactly the
centered neutral bilinear of Bilinear (1), in field order. Use
$\psi$ there, so that conversion to the reading letters $X$
would introduce the minus of Generation §2. No further elementary
row remains. In the product of that field and the two currents a
current-bilinear subset has odd parity and weight $5/2$, below
the first odd field. The two-current subset has disjoint profiles.
The three-label subset has weight two, allowing only numerical terms
at the full diagonal, again disjoint. The singleton subtraction
vanishes by Matching §1. These are all subsets by Contact comparison
(1), Products (2),(8) and Translations (5). Thus the completed
microscopic **purely physical** three-label evaluation applies, even
when the probe site meets one of the currents. Bilinear §8 leaves
a mixed problem with additional elementary rows open. That problem
has not been used as an input.

**Normalization.** The four opposite-spin pairs are a basis of the
neutral part of the six alternating pairs in Running (1). In the
notation of Bilinear (1),(9) choose the reference vector $v_N$
such that $\tfrac12\psi^T B_N(v_N)\psi$ is precisely the ordered
color sum at a site. Both the neutral coefficient map and its inverse
are bounded on the selected tail. Here is the bound without requiring
a further extraction for convergence of that map. Write $U^{\rm cmp}$
for the change of scheme in Matching (2), distinct from our Hessian.
On the neutral span, in the fixed bases of Bilinear §6,
$$
 \mathsf Z_{d,N}
   = (a_0^{(1)})^3 h^{-2}
          \Big(\prod_{j<N_1}\lambda_j^{\rm a}\Big)^{-1}
                 (U^{\rm cmp}_{d,N})^{-1}.
$$
Running Lemma 1 and (3) at $s=0$ bound the product and its reciprocal.
Matching (6) bounds the two change-of-scheme matrices on this invariant
span. Fixed coordinate conversions cost constants. In particular
$|v_N|=O_d(1)$. The statement uses the signed-placement hypothesis
and threshold of Running. There is no appeal to a bounded inverse
on the two charged mass directions.

For just the vanishing in (8) one may use a weaker estimate. By
Matching (1), $a^3 C^2$ is the scaled lowest lift at weight three
times the fixed reference factor and the inverse square of the slot
weight. Indeed the $M_{0,N}^{-4}$ in the lift is precisely the
volume factor of that formula. Amplitudes (2) bounds this scaled lift
in both directions by $C_\delta\exp(C_\delta x_N^\delta)$.
The slot weight and its reciprocal cost only a power of $x_N$.
With $0<\delta<1$ and $x_N=O(\log(1/a))$ this gives
$|v_N|\le C_\epsilon a^{-\epsilon}$ for every $\epsilon>0$.
It costs an extra $a^{-\epsilon}$ in the two bounds in (8) and
still gives vanishing. The sharp powers here use Running.

**A joint test on the torus.** For each probe site $x$ and other
positions $y,y'$ put
$$
 \Xi_x(z,y,y')=\mathcal V_d^{-1} f(y-z+x)g(y'-z+x),
 \qquad \mathcal V_d=d^4.
$$
Take the spin extensions of $f,g$. The two seam signs cancel in
$z$ and also in $x$. The separation in $y,y'$ persists under
every simultaneous translation. Write $R_{pr,d,N}(x)$ for the
completed physical evaluation just described on $\Xi_x$, with
bilinear vector $v_N$. At every center $z$ use the microscopic
translation by $z-x$, including the spin signs on the two currents.
The two probes at the same site move with total spin sign one. The
three equal color contributions and the one power of $a$ in
Bilinear (1) give the exact identity
$$
 R_{pr,d,N}(x)
  = a\sum_z\mathcal V_d^{-1}\,3U_{(x,c,p),(x,c,r)}
  = 3 a^{-3}U_{(x,c,p),(x,c,r)} . \tag{9}
$$
The family of joint tests is bounded smoothly on the fixed torus.
Take a finite partition into lifted product charts, with a constant
allowed to depend on $d$. Limits (1), the translation correction
and the Fourier summation of Joint Volume (4) bound the evaluations
uniformly in $x,N$ on the tail. One can use $D=5,m=10,r=44$
for these three labels. This proves the cubic entry bound without
evaluating any limiting distribution at an unsmeared point.

There are $3(d/a)^4$ diagonal blocks of size four. All other entries
are zero by gauge invariance. Each block has operator norm $O_d(a^3)$,
and the total sum of squares is $O_d(a^2)$. By (4a), the two
unmarked factors in (4) are signed permutation matrices, so both
norms agree for $U,V$. This proves (8).

## 7. Sharpness with the same physical law

For the two choices of reflected pair in §5, set $U^i,V^i$ equal
to their full responses and $G_{ii,d,N}$ equal to their field-order
vacuum readings. The radii and one interior level can be chosen so
that at every sufficiently large selected fixed $d$,
$$
 \begin{gathered}
 G_{11,d,N}-G_{22,d,N}\longrightarrow G_{11,d}-G_{22,d}\ne0,\\
 \|\Delta U\|_{\mathrm F}=\|\Delta V\|_{\mathrm F}
                 \asymp_d a,\qquad
 \|\Delta U\|_{\mathrm{op}}=\|\Delta V\|_{\mathrm{op}}
                 \asymp_d a^3 . \tag{10}
 \end{gathered}
$$
Here $\Delta$ means first minus second, and both estimates hold
also for each single response. All three comparisons use the same
action, denominator, AP character and cutoff sequence.

**A separated test for a lower bound.** In the rescaled free comparison
of §5 put a third integral-one bump $h_0$ about zero, between the
bumps about $-i e_4$ and $i e_4$, $i=1,2$. For a unit spin basis
component $\alpha$ of chirality $\sigma$, take the Wick bilinear
in field order
$$
 B_0={:}\psi_\alpha\cdot(C\gamma_4\psi)_\alpha{:}.
$$
It is neutral since the spin reflection exchanges chiralities.
At the three centers the modulus of the free three-point value with
$\Theta v,v$ of §5 is
$$
 \frac{24}{\pi^6(2i)^4 i^6}. \tag{11}
$$
Indeed the only surviving spin pairing joins the reflected external
spin to the first middle slot and the other middle slot to the
positive-time spin. A pairing within the middle field is excluded
by Wick order. The other cross pairing has equal chiralities.
Each nonzero spin line has modulus $1/(\pi^2 i^3)$ by Matching §2.
The two reflected curvature combinations contract to
$8/(\pi^2(2i)^4)$ by Generation (3), with one free color sum of
size three. The sign of the ordered bilinear does not affect (11).

The two moduli are positive and distinct. Choose all three radii
small and fixed to retain these inequalities simultaneously with the
Gram inequalities in §5, by continuity on the separated sets. This
step uses the full smeared three-point kernel. Apply Short (9) for
three fields with the two adjusted current vectors of Original
Exchange (2) and the middle reading $e_q(B_0)$, converting the
bilinear to reading order as in Generation §2. The errors in the two
adjusted vectors tend to zero as $P_q^C\varepsilon_q^2$, and the
comparison error tends to zero for the fixed bumps. The two current
normalizations give the same nonzero multiplier for both profiles.
Thus a single sufficiently large **fixed** interior level $q$
preserves the strict inequalities for the physical two- and
three-point functions. Short (4) expresses the middle field in the
fixed reference coordinates. At weight three only bilinears occur.
Its neutral projection suffices since any charge-two summand vanishes
against the two currents by AP Common (Q). Use that same reference
field and physical bump in both experiments.

Call the resulting microscopic three-point readings $T^i_{d,N}$.
The common physical limits imply that each and their difference
have moduli bounded away from zero at all sufficiently large selected
periods and then all sufficiently large cutoffs. These are iterated
lower bounds with onsets, with no assertion of positivity at cutoff.
The middle field only tests the response and has not become a third
Legendre coordinate.

**Norm cost.** By the reduction in §6 and Bilinear (1), for a common
matrix of weights $W_N$ one has
$$
 T^i_{d,N}=a\sum_{e,f}(W_N)_{ef}U^i_{ef},\qquad
 a^4\|W_N\|_{\mathrm F}^2\le C_d .
$$
In fact use just one order for each opposite spin pair, at a common
site and color. Its coefficient is the fixed middle profile times the
coefficient of that pair in the normalized bilinear. These coefficients
are bounded by §6 and there are $O_d(a^{-4})$ such positions.
Cauchy–Schwarz gives
$$
 a^2|\Delta T_{d,N}|^2\le C_d\|\Delta U\|_{\mathrm F}^2 .
$$
The triangle inequality also gives
$|\Delta T_{d,N}|\le C'_d a^{-3}\max_{e,f}|\Delta U_{ef}|$.
Together with (8) this proves (10), and the proof for each response
is identical. The signed permutations are common to both trials.

A reconstruction function of the full marked Hessian alone which
returns these two pair values must therefore have Lipschitz constant
at least of order $a^{-1}$ in Frobenius norm and $a^{-3}$ in
operator norm. On the two inputs these orders are attained by the
ratio of output distance to input distance. Even uniform continuity
with a common modulus at these pairs fails. This concerns the raw
counting norms and these two physical probes. The exact finite
formula, rescaled testing and additional data on the profiles are
consistent with this loss.

## 8. What is lost at fixed positive widths

Keep a fixed finite roster of the original distinct positive physical
noisy widths, zero tilt and no spectator sources. For either separated
reflected pair of §5, Block (1) factors every coefficient, with
error $O_d(a_N^{1/4})$, into a common measured polynomial and the
corresponding physical mark coefficient at that cutoff. This holds
also for the empty and singleton sublists. After projection to the
empty auxiliary output, write these two factors as $L_N(\eta)$
and $R_N(\tau)$. Both constant terms are one. Their coefficients
are bounded at this fixed period and fixed dimension, by the bounded
shared noise and the separated physical limits. Dividing by the
marked scalar and taking the finite logarithm therefore gives
$$
 W_N(\eta;\tau)=\log L_N(\eta)+O_d(a_N^{1/4})
$$
coefficientwise. Use the dimensionless noisy coordinates of Inverse
§1, a fixed rescaling at these widths. Its inverse bound (1) and the
fixed finite recursion give the same order for every mark-dependent
coefficient of the normalized classical transform. In particular the
normalized response tends to zero for both reflected tests of §5,
whereas the two physical pair values have distinct nonzero limits.
This is a failure of recovery from the **limiting normalized responses
alone** on that roster. The cancellation at factorized tilt in
Inverse (7)–(9) is already upstream. Fixed-width Legendre (1)–(3)
uses a different source regime from (8)–(10) here. The fine
directions in (4b) are not among its fixed physical widths. It does not compare two actions or two choices
of vacuum constant. The finite fine-source trace in §2, the restored
scalar, a growing list of widths, general joint tilts and transformed
singlet probes are different data. Original Exchange (5)–(7) gives
a nonzero exchange for the enlarged singlet column.

The new conclusions are (2), its full and restricted realizations,
the weighted version (5)–(6), and the estimates and physical
separation examples (7)–(11). Section 8 places the two tests in the
known fixed-width regime. The axial selection, positive
Gram witness and energy selection are upstream results. The limits throughout remain
conditional on the original physical suppliers. No conclusion is
drawn for arbitrary higher collisions, marked non-singlet histories
or individual uncorrected terms of the microscopic Ward equation.

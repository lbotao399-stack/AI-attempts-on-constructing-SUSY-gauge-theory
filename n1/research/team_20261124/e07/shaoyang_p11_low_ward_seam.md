# E07 P11: a low-mode seam bound and an actual low-mass obstruction

Issue #16, `E07-wilson`, Wilson–Majorana. Human operator: Guo Shaoyang.
Author: ChatGPT, GPT-6 Astra Pro, with separately attributed calculation
agents `seam_route` and `low_minor_route`. Existing human owner
`lbotao399-stack` is unchanged. Distinct AI acceptance review is recorded
in `shaoyang_p11_review.md`; it is not external human refereeing.

Main/input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Requested starting PR #240: `559829f4b8d90e86edfe44d34fd72dab11b511bf`.
Frozen criterion: `b1ad828db63243a62941cc7416fe970710ffc654`, E07.
All imported mathematical lemmas below are on the main/input commit;
#240 supplies the question and notation, not an unreviewed proof dependency.
The source manifest binds the exact imported bytes.

## 1. Result and exact scope

For the complete original thermal Wilson matrix, low modes cannot put
arbitrary mass on a fixed number of time slices: (5) gives an all-field
bound with an explicit cutoff factor. Equations (9)–(11) insert it into
the retained low current minor, including physical kernels and the true
normalizing partition function. Equations (13)–(15) separately bound the
bare low mass insertion and display the cost of electric/magnetic mixing.
Finally, an explicit compact-link family has, with the original AP
boundary and fixed smooth thermal profiles,

$$
 m_N=\frac1{2592N^2},\quad b_N=N^{-1/8},\qquad
 \|\mathcal M^L_N(f,f;U_N)\|>\frac{N^4}{20g_N}.                 \tag{1}
$$

This last assertion is an actual fixed-link conditional source function,
not a gauge-averaged lower bound. It disproves uniform pointwise smallness
inferred solely from the small bare mass. The full Ward identity can still
have cancellations. None of the results closes E07 or tunes a mass.

Use the full compact SU(2) link space, one adjoint Majorana field, $N^4$,
$3\mid N$, $a=\ell/N$, $g_N^2=K/\log N$, and
$|m|\le1/2592$. Spatial fermions are periodic and temporal fermions AP.
CW denotes `stage30_20261124/wilson/ward/current_and_ward.md`, SLD its
`source_link_derivative.md`, HE denotes
`stage35_20261124/currents/local_high_energy_subtraction.md`, and PC its
`positive_mass_contact.md`; these paths are relative to `n1/research/`.
Gamma matrices and $C$ use the pinned transfer basis, with $C$ unitary.

Write $D=D_W(m)=K+W+m$, $H=\gamma _5D$, $V=N^4$. HE's smooth even
cutoff obeys $0\le\chi\le1$, equals zero on $[-1/2,1/2]$ and one
outside $[-1,1]$. Put

$$
 \eta_b(H)=1-\chi(H/b),\qquad P_b=\mathbf1_{[-b,b]}(H),\qquad
 C_b=b^{-1}m_\chi(H/b)\gamma _5.                              \tag{2}
$$

$P_b$ is an auxiliary spectral projection used to prove inequalities.
The physical subtraction remains the smooth $C_b$, not a projection.
No field or source degree is removed. On invertible fields only, write
$L_b=H^{-1}\eta_b(H)\gamma _5=D^{-1}-C_b$.

## 2. All-field concentration on temporal slices

For $v=P_bv$, unitarity of all transported shifts, including their AP
signs, gives the exact Wilson energy identity and bound

$$
 m\|v\|^2+\frac12\sum_{\mu=0}^3\|(T_\mu-I)v\|^2
 =\operatorname{Re}\langle v,Dv\rangle
 \le \|v\|\|Hv\|\le b\|v\|^2.                              \tag{3}
$$

Thus $P_b=0$ if $m>b$. Otherwise the temporal energy $E_0$ is at most
$2(b-m)\|v\|^2$. Let $s_t$ be the norm of the full spatial, color and
spin slice of $v$, and $S=\sum_ts_t^2$. Norms, unlike spinors, have a
periodic continuation. The reverse triangle inequality under the actual
unitary temporal link gives $\sum_t(s_{t+1}-s_t)^2\le E_0$. For this
nonnegative cyclic sequence,

$$
 \max_t s_t^2-\frac SN
 \le\frac12\sum_t|s_{t+1}^2-s_t^2|
 \le\sqrt{S\sum_t(s_{t+1}-s_t)^2}\le\sqrt{SE_0}.             \tag{4}
$$

The first inequality follows because the total variation traverses both
the maximum and minimum; the second uses
$\sum_t(s_{t+1}+s_t)^2\le4S$. If $\Sigma$ is any $q$ complete
time slices, sum (4) over them and also use the trivial bound by $S$:

$$
 \boxed{\|P_\Sigma P_b\|^2\le\theta_q(N,b,m)
 :=\min\{1,q[N^{-1}+\sqrt{2(b-m)}]\}.}                        \tag{5}
$$

Equation (5) holds on every compact field for the entire declared mass
interval whenever $m\le b$, independently of the sign of its Pfaffian.
For $m>b$ set $\theta_q=0$. The right low space is
$\gamma _5P_b\gamma _5$; since $P_\Sigma$ commutes with $\gamma _5$,
it has the same restriction bound. One restricted endpoint gains
$\sqrt{\theta_q}$; two restricted endpoints gain the product of their
square roots.

For $m\ge0$, $b=N^{-1/8}$, fixed $q$,
$\theta_q\le\min(1,q[N^{-1}+\sqrt2N^{-1/16}])$, so the restriction
norm is $O(\sqrt qN^{-1/32})$. At fixed negative mass this bound does
not tend to zero. For a general negative-mass trajectory the displayed
$b-m$ must be retained. This is a bound on low fermion vectors before
curvature multiplication, not a bound on the fraction of the actual
current located at the seam; curvature may concentrate there.

The $1/N$ term is necessary: on an odd compatible lattice, constant
temporal links $U_0=-i\sigma _3$ and
$v_t=(-1)^te_1\otimes s$ give $T_0v=v$, $Dv=mv$, for any of the
four constant spinors $s$; all other links are identity. Every slice
has exactly $S/N$. Conversely with identity links and odd $N$, the
same AP checkerboard has central derivative zero but $Wv=2v$. The
central difference cannot replace the positive energy in (3).

## 3. The complete minor, including every zero stratum

Let $p(U)=\operatorname{Pf}(CD)/\operatorname{Pf}(C)$, with the original
orientation, and let $\mathcal K$ be the complete two-point coefficient
$\int d_C\lambda\,e^{-\lambda^TCD\lambda/2}\lambda\bar\lambda$.
It is a matrix of complementary Pfaffian minors. On invertible fields
$\mathcal K=pD^{-1}$; globally it is polynomial and obeys
$D\mathcal K=\mathcal KD=pI$. Define

$$
 \mathcal L_b=\mathcal K-pC_b.                               \tag{6}
$$

This is the full two-source residual in HE §2, smooth in the gauge
field. The whole Grassmann source polynomial, including every other
degree and its high Gaussian factor, remains present.

Put $M=6V$. The singular values of the complex skew matrix $CD$
occur in pairs; let $\sigma_1,\ldots,\sigma_M$ list one from each pair.
They are also the paired singular values of $D$, because $C$ is
unitary. Define a division-free nonnegative function

$$
 \Xi_b(U)=\max_{1\le j\le M}
  \left[(1-\chi(\sigma_j/b))\prod_{k\ne j}\sigma_k\right].       \tag{7}
$$

Then, on all fields, including every physical kernel,

$$
 \|\mathcal L_b\|=\Xi_b,\qquad
 \mathcal L_b=P_b\mathcal L_b\gamma _5P_b\gamma _5.             \tag{8}
$$

Indeed $|p|=\prod_j\sigma_j$, since $|\operatorname{Pf}C|=1$.
On invertible fields (8) follows from Hermitian functional calculus
and (6). The norm in (7) is continuous, so the norm equality extends.
Invertible fields are dense at each allowed $m$: the Pfaffian is a
nonzero real-analytic function on the connected compact link manifold.
At identity links the free thermal symbol cannot vanish in the declared
mass interval $if all sine components vanish, the AP temporal momentum
can only be (\pi), giving Wilson energy at least two$.
At a kernel, $p=0$ and the two polynomial identities above give the
left kernel support and the right $\gamma _5$-conjugate support in
(8), without any continuity assertion about a sharp spectral projection.

With one zero singular pair, (7) equals the product of the other pairs
and can be nonzero: this is two-source saturation. With two or more zero
pairs, it is zero, while higher source coefficients still survive.
For the actual Wilson model at bare $m=0$, CW §4 proves kernel
dimension a multiple of four; the two-source kernel value therefore
vanishes, consistently with (7). No generic corank-two example is being
asserted to occur at that endpoint.

Let $Z_m=\int dU\,e^{-S_W/g^2}p(U)>0$. Its thermal positivity on the
declared interval is the inherited physical trace statement in
`stage25_20261124/source_transfer_theorem.md` §5, with CW (3)'s common
normalization. Define the actual remaining scalar integral

$$
 I_{N,m}(b)=\frac1{Z_m}\int dU\,e^{-S_W/g^2}\Xi_b(U).          \tag{9}
$$

It is finite at every fixed cutoff by compactness and (7). This is not
a cutoff-uniform estimate; the signed partition in its denominator is
unchanged. For $m>0$, PC §1 and $|H|\ge m$ give the useful bound
$I_{N,m}(b)\le1/m$. That bound is not extended to $m=0$ or negative
$m$. Equation (9), including its actual denominator, remains the
definition on those masses.

## 4. Insertion in the original low Ward seam

Keep the full external $4\times4$ matrix. Define rows and columns
$R_{\mu,f}=(\overline{f_x}\gamma(F_x^a)\gamma_\mu)_{x,a}$ and
$S_h=(\gamma(F_y^a)h_y)_{y,a}$. Raw lattice $\ell^2$ norms are used;
HE §3 gives $\|R_{\mu,f}\|\le12\|f\|_2$,
$\|S_h\|\le12\|h\|_2$. For any $f$ supported on $\Sigma$, (5),(8)
give the pointwise inequality

$$
 \|R_{\mu,f}\mathcal L_bS_h\|
 \le\sqrt{\theta_q}\,\|R_{\mu,f}\|\|S_h\|\Xi_b.               \tag{10}
$$

For the parameter equal to one on a fundamental temporal interval,
the AP central difference $\sigma=D_0^c1$ is $+1$ on $t=0$,
$-1$ on $t=N-1$, and zero elsewhere. The low part of its actual
canonical Ward seam is
$\mathcal S_L[G]=-(gZ_m)^{-1}\int e^{-S_W/g^2}G R_{0,\sigma}\mathcal L_bS_h$.
Here the current's factor $a$ cancels the $1/a$ in the physical
difference; no power of $a$ is omitted. Consequently

$$
 \boxed{\|\mathcal S_L[G]\|
 \le\frac{144}{g}\sqrt{2N^3\theta_2}\,
      \|h\|_2\|G\|_\infty I_{N,m}(b).}                       \tag{11}
$$

This is an inequality for the original normalized interacting integral,
with its remaining nonnegative integral fully displayed. A sharper,
still exact target replaces the last product by
$Z_m^{-1}\int e^{-S_W/g^2}|G|\|R_{0,\sigma}\|\|S_h\|\Xi_b$
times $\sqrt{\theta_2}/g$. Keeping curvature inside that integral
can matter substantially. The crude source bound has
$\|h\|_2\le N^2\|h\|_\infty$; it does not prove a vanishing seam.
With a second canonical $1/g$ in the spectator, every displayed
two-source bound has an additional $1/g$.

No isolated low-mode theory is defined. In the exact identity
$D_a+T_W=C_a-L_W-R_W$ of #240, (11) bounds the seam contribution
inside the *same* $L_W$. Its existing high subtraction and remainder
are held fixed. $C_a$ still differentiates all gauge-dependent source
rows and $G$. Every term of CW (19) and every 0-, 2-, and 4-position
minor of SLD (7) remains; no derivative of a field-dependent cutoff or
source row is silently removed by asserting a new low-only Ward identity.

## 5. Bare mass and the two mixing channels are different estimates

For $m>0$ put

$$
 Q_b=m|H|^{-1}\eta_b(H),\quad0\le Q_b\le P_b,\qquad
 mL_b=\operatorname{sgn}(H)Q_b\gamma _5.                     \tag{12}
$$

The commuting sign matrix and Cauchy–Schwarz give, for complete source
columns $u,v$,

$$
 |m u^\dagger L_bv|
 \le(u^\dagger Q_bu)^{1/2}
       (v^\dagger\gamma _5Q_b\gamma _5v)^{1/2}.               \tag{13}
$$

Average in the *original* positive gauge marginal
$d\nu_m=Z_m^{-1}e^{-S_W/g^2}p(U)dU$. For either actual electric or
magnetic mass row $R_f^A$, $A=E,B$, define positive $4\times4$ matrices.
Here $R_f^A=(\overline f_x\gamma(F_x^{A,a}))_{x,a}$ has no
$\gamma_\mu$: $\gamma(F^{E,a})=\sum_i\gamma^{0i}F_{0i}^a$ and
$\gamma(F^{B,a})=\sum_{i<j}\gamma^{ij}F_{ij}^a$. Explicitly set
$E_A=\mathbb E_{\nu_m}[R_f^AQ_b(R_f^A)^\dagger]$ and
$E_h=\mathbb E_{\nu_m}[S_h^\dagger\gamma _5Q_b\gamma _5S_h]$.
Then, with all spin components retained,

$$
 \left\|\frac m g\mathbb E_{\nu_m}[G R_f^AL_bS_h]\right\|
 \le\frac{\|G\|_\infty}{g}\sqrt{\|E_A\|\|E_h\|}.            \tag{14}
$$

For fixed lattice mixing coefficients $\mu_E,\mu_B$, the corresponding
sum has instead the bound

$$
 \frac{\|G\|_\infty}{gm}
 \left(|\mu_E|\sqrt{\|E_E\|}+|\mu_B|\sqrt{\|E_B\|}\right)
 \sqrt{\|E_h\|}.                                           \tag{15}
$$

Their physical coefficients are $\mu_A/a$; the current-pair $a$
again cancels. In particular, choosing a small $m$ does not control
$\hat\mu_E$, $\hat\mu_B$, or their difference. The inventory's
strong condition $N|\hat\mu_E-\hat\mu_B|\to0$ is retained. For a
seam-supported row one may use $Q_b\le P_b$ and (5) in (14), but the
unmultiplied seam in (11) still needs (9). At negative mass (12)'s
contraction property is unavailable; (7)–(11) retain the honest signed
normalization. No hidden positivity assumption is made there.

There is also an exact positive-mass bound in terms of the original
partition response. At fixed $N,g$, with exactly the $D$-normalized
$Z_m$ of (9),

$$
 \operatorname{Re}D^{-1}
 =D^{-1}(m+W)D^{-\dagger}\ge m(D^\dagger D)^{-1}=mH^{-2},
 \quad Q_b^2\le m\,\operatorname{Re}D^{-1},
 \quad \mathbb E_{\nu_m}\operatorname{Tr}Q_b^2
      \le2m\,\partial_m\log Z_m.                            \tag{15a}
$$

The last step uses $\partial_m\log p=\operatorname{Tr}D^{-1}/2$;
the trace is real here. Since $\|mL_b\|=\|Q_b\|
\le\min(1,\sqrt{\operatorname{Tr}Q_b^2})$, Jensen gives for the actual
full mass row $R_f^E+R_f^B$,

$$
 \|\mathcal M^L[G]\|\le
 \frac{144}{g}\|f\|_2\|h\|_2\|G\|_\infty
 \min\{1,\sqrt{2m\,\partial_m\log Z_m}\}.                     \tag{15b}
$$

This is a bound on the full spin matrix; the trace only supplies an upper
bound. It gives a concrete remaining estimate on the same interacting
partition function. No decay is asserted without controlling that
response and the source factors. A hopping-normalized partition would
require differentiating its mass-dependent conversion factor as well.

## 6. Actual AP compact-link family proving (1)

At positive mass the fixed-link function in (1) is, explicitly,

$$
 \mathcal M_N^L(f,h;U)=\frac m g R_fL_bS_h,\qquad
 R_f=R_f^E+R_f^B.                                         \tag{15c}
$$

It is a conditional two-source quotient only where $p>0$. Its original
gauge-averaged numerator is instead $(m/g)\int e^{-S_W/g^2}R_f\mathcal L_bS_h$,
divided by the actual $Z_m$. The notation $\mathcal M^L[G]$ in (15b)
means that averaged quantity with multiplier $G$.

Quaternions represent $wI-i\mathbf v\cdot\boldsymbol\sigma$, so
curvature components in CW's $T_a=-i\sigma_a/2$ basis are $F^a=2v_a$.
Take $q=(3/5,0,0,4/5)$, $j=(0,1,0,0)$, and periodic gauge links

$$
 U_1(x)=q^{x_2\bmod3},\quad U_0(x)=
 \begin{cases}j&t=N-1,\\1&\text{otherwise},\end{cases}
 \qquad U_2=U_3=1.                                         \tag{16}
$$

All links preserve the color-3 line as a line. At the temporal seam
$\operatorname{Ad}(j)e_3=-e_3$, so the *original AP sign* times this
transport fixes it. The full color-3 reducing block of the original
matrix is therefore the periodic free Wilson matrix. The other two
colors remain present. This is a property of one allowed gauge field,
not an exchange of the physical thermal boundary for a periodic trace.

Direct multiplication of the four clover paths in CW (4) gives only
color 3, planes (01) and (12). Across $x_2\bmod3$,

$$
 F_{12}^3=(4/25,-8/5,4/25),\quad
 \overline F_{12}^3=-32/75;\qquad
 \overline F_{01}^3(t)=\frac{88}{625}
   (\mathbf1_{t=0}-\mathbf1_{t=N-1}).                        \tag{17}
$$

Bars in (17) mean spatial average. The exact verifier also checks every
other plane and color is zero. All curvature sources thus couple only
to the stated complete reducing block; this vanishing is proved for
this field, not imposed as a source truncation.

Set $f=h=\sin(\pi t/N)$, the sampling of the fixed smooth thermal
section $\sin(\pi z_0/\ell)$. Then

$$
 C_f=V^{-1}\sum_xf_x\gamma(F_x^3)=A_N\gamma^{01}+B_N\gamma^{12},
 \quad A_N=-\frac{88\sin(\pi/N)}{625N},\quad
 B_N=-\frac{32\cot(\pi/(2N))}{75N}.                          \tag{18}
$$

The two bivectors anticommute and square to $-I_4$, hence
$C_f^2=-(A_N^2+B_N^2)I_4$, retaining every external spin component.
Convexity of $\tan$ on $[0,\pi/6]$ gives
$\tan x\le(2\sqrt3/\pi)x$, hence
$B_N^2\ge1024/16875$ for every $N\ge3$.

The entire periodic free symbol is
$D_m(p)=(m+w(p))I+i\sum_\mu\gamma_\mu\sin p_\mu$,
$w=\sum_\mu(1-\cos p_\mu)$. For $u_\mu=\sin^2(p_\mu/2)$,

$$
 w^2+\sum_\mu\sin^2p_\mu
 =4\sum_\mu u_\mu+8\sum_{\mu<\nu}u_\mu u_\nu.               \tag{19}
$$

Thus every nonzero momentum has singular gap
$\delta_N\ge2\sin(\pi/N)\ge4/N$. With $m_N,b_N$ from (1),
$m_N<b_N/2$. On the full four-spin zero-momentum space the low
inverse equals $1/m_N$; on its complete complement,

$$
 \|m_N L_b-P_0\|\le m_N/\delta_N.                           \tag{20}
$$

Here (20) is restricted to the complete color-3 block, not asserted on
the unused charged block. The actual source pair has zero charged
components. HE's row norm bound gives

$$
 \|g_N\mathcal M_N^L-V C_f^2\|
 \le144V m_N/\delta_N\le\frac{V}{72N}.
 \quad
 \|\mathcal M_N^L\|\ge\frac V{g_N}
 \left(\frac{1024}{16875}-\frac1{72N}\right)>\frac V{20g_N}.   \tag{21}
$$

This proves (1) for every compatible $N$, for any HE cutoff with the
stated support and range. It is not an extrapolation from numerical sizes.
The field is rough: its exact Wilson action is

$$
 S_W(U_N)=\frac{208}{75}N^4+\frac{7808}{1875}N^3.             \tag{22}
$$

Its singleton has zero Haar mass. Neither this proof nor the finite tests
give a lower bound on a neighborhood's actual source-weighted probability.
Equation (22) explicitly retains the large Boltzmann cost. No interacting
expectation lower bound, tuned-mass obstruction or E07 no-go follows.

**Boundary negative control.** Replace only $j$ by the identity, retaining
the physical AP fermion sign and all spatial links. The color-3 symbol is
now AP free and has gap at least $2\sin(\pi/(2N))\ge2/N$. The same
source function satisfies
$\|g_N\mathcal M_N^L\|/V\le1/(36N)$. Thus the mechanism in (21)
depends on an allowed gauge holonomy, not a secretly changed regulator.

**Kernel and saturation.** At $m=0$, a zero vector must have zero Wilson
energy and be covariantly constant. A noncentral color-3 plaquette forces
its color into that line; (16) permits exactly the four constant spinors
there. Therefore the full kernel has dimension four and
$p(m)=m^2p_\perp(m)$, $p_\perp(0)\ne0$. Its exact zero-mode source
factor is

$$
 m^2\exp[-\eta_0^TC_0^{-1}\eta_0/(2m)]
 =m^2-\frac m2\eta_0^TC_0^{-1}\eta_0
     +\frac18(\eta_0^TC_0^{-1}\eta_0)^2.                     \tag{23}
$$

This terminating polynomial includes $m=0$: the quadratic minor vanishes
and the quartic saturation survives. The four curvature-source components
restrict to the kernel through the invertible $C_f$, so their quartic
saturation is also nonzero. The high inverse is zero on this kernel and
does not erase it. The positive-mass conditional $1/m$ is never used to
define a source at a Pfaffian zero. At fixed $N$, none of (21) contradicts
continuity of the fully integrated polynomial mass insertion as $m\to0$.

## 7. Failed shortcuts, reproducibility, and the remaining estimate

The first attempted conclusion, that low spectral support by itself makes
the thermal seam negligible, stops at (11): $I_{N,m}(b)$, curvature and
growing support are still required. The independent small-mass route is
refuted pointwise by (21), with the inverse and all saturated coefficients
accounted for. The usable replacements are the quantitative seam factor,
the division-free integral (9), and the actual positive-mass energy bound
(14), not a conservation claim.

The next quantity to estimate is the curvature-weighted version of (9)
in (10)–(11), along the *same* tuned mass/coupling window as the bulk
electric/magnetic coefficients. One must then control their signed
combination with all other CW (19) defects and source contacts. A bounded
gauge multiplier does not bound its $QG$ contact. Higher source degrees
and SLD's differentiated four-position minors require their own joint
estimates; the two-source norm theorem here is not promoted to those.

Reproduce from repository root, standard-library CPU only:

```sh
python3 -I -B n1/research/team_20261124/e07/shaoyang_p11_verify.py
git diff --check
```

The verifier checks immutable source hashes; exact rational temporal
transport and trace inequalities; complete skew cofactors and saturation;
the four actual clover loops and AP sign; full four-spin Clifford identities;
and finite full-momentum reductions with the stated numerical tolerances.
Its negative controls retain the checkerboard Wilson energy, saturated
cofactor, and identity gauge seam. The all-$N$ claims are established by
the proofs above, not by the finite checks. The committed receipt records
the actual commands, source/script hashes and outputs. The distinct review
names its checked scientific commit and any remaining acceptance gates.

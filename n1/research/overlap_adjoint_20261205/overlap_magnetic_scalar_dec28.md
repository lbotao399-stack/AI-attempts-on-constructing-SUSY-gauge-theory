# A uniform separated pair from four finite columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap after D08, D09 and F05. Magnetic reference for U14–U17.
Input main **bfb7a921d0057696512c8b93a2c8dcc48c003eb8**.

Use the [reference](overlap_magnetic_reference_dec28.md),
[transfer](overlap_magnetic_transfer_dec28.md) and
[pointwise estimates](overlap_magnetic_pointwise_dec28.md).
The analytic inputs beyond the grid are those of
[Pair](../mass_gap_20261227/gap_twisted_pair_dec27.md),
[Functional](../mass_gap_20261227/gap_periodic_functional_dec27.md)
and [Nonvanishing](../mass_gap_20261227/gap_nonvanishing_dec27.md),
including their November hypotheses.
We give a fixed choice of separated profiles and a uniform numerical
margin **inside** Pair (9). The physical scalar keeps all exterior
factors.

## 1. Two profiles chosen before the last delay

On the six-dimensional unperturbed plus trial space take the
first-coordinate bond with the unperturbed seam transport $T_o$
back to site $o$. The smooth sample derivative and the Gram lower
bound give [trial_bonds](MagneticGrid/TrialBond.lean), namely
$$
 n^2\sum_{\substack{o\\\mathrm{sites}}}
         \|T_o v(o+e_1)-v(o)\|^2\le C^2\|v\|^2
$$
for every trial column $v$ and one fixed $C>0$. Fix a power
$K$ of three with $K\ge12C$ before the choice of $L$ and $h$.
By [First boxes §1](overlap_division_small_dec24.md) and Pair (1),
$n=n_0 d$ with $n_0=32\cdot3^{j_0}$ and $d$ a power of three,
$d\to\infty$ in the choice of $x$. Thus $k=n/(4K)$ is eventually
a positive integer. Keep this $K$ fixed.

Use the smooth transition of [Profiles](MagneticGrid/Profiles.lean),
zero for argument at most zero and one for argument at least one,
with values in $[0,1]$. In coordinates $y$ on the unit torus take
$$
 \begin{aligned}
 f(y)&=\operatorname{smoothTransition}(4\cos(2\pi K y^1)-1),\\
 g(y)&=\operatorname{smoothTransition}(4\cos(2\pi K y^1+\pi)-1).
 \end{aligned}
$$
Both have nonempty open unit plateaux. Their closed supports require,
respectively, cosine at least $1/4$ and at most $-1/4$ in the first
phase. Their periodic distance is at least $1/(4\pi K)$ by the
derivative bound. The four translates by $0,k,2k,3k$ sites in
direction one have sum at least one for each profile. In fact the
cosines are the two signs each of the initial cosine and sine,
and at least one is at least $1/2$. This statement on the native
site permutation, including wrap-around, is
[grid_capture](MagneticGrid/RegulatorProfile.lean).

For a unit trial column $v$ put $w(o)=\|v(o)\|^2$.
Since $T_o$ is isometric,
$$
 \begin{aligned}
 \sum_{\substack{o\\\mathrm{sites}}}|w(o+e_1)-w(o)|
 &\le\left(\sum_{\substack{o\\\mathrm{sites}}}
    (\|v(o+e_1)\|+\|v(o)\|)^2\right)^{1/2}
       \frac Cn\le\frac{2C}n ,\\
 1&\le 4\langle v,fv\rangle+(0+k+2k+3k)\frac{2C}n
       =4\langle v,fv\rangle+\frac{3C}K .
 \end{aligned}
$$
Here $f$ acts by multiplication by $f(o/n)$. The second line
uses the first after changing variables in each translated sum
and telescoping the density. Thus $\langle v,fv\rangle\ge3/16$,
also for $g$.

For any $u$ in the perturbed missing space $E$ take its projection
$v$ onto the plus trials. [Opposite (7)](overlap_magnetic_opposite_dec28.md)
gives $\|u-v\|\le\|u\|/128$. Using
$(a+b)^2\le5a^2/4+5b^2$ at each site yields
$$
 \begin{aligned}
 \frac3{16}\left(\frac{127}{128}\right)^2\|u\|^2
 &\le \frac3{16}\|v\|^2\le\langle v,fv\rangle\\
 &\le\tfrac54\langle u,fu\rangle+\frac5{128^2}\|u\|^2,\\
 \langle u,fu\rangle&\ge\|u\|^2/8,\qquad
 \langle u,gu\rangle\ge\|u\|^2/8 .
 \end{aligned}                                                        \tag{1}
$$
See [TrialCapture](MagneticGrid/TrialCapture.lean) and
[ShiftCapture](MagneticGrid/ShiftCapture.lean). No gradient
of an unknown zero column is needed in (1).

## 2. The ordered coefficient and both signs

Use an orthonormal paired frame $u,u',v,v'$ with
$u'=-J_{\rm spin}\bar u$ and $v'=-J_{\rm spin}\bar v$.
Such a frame exists by dimension four and invariance under the
antiunitary of square $-1$. Choose $u$ unit and $v$ unit perpendicular
to $u,u'$. Antiunitarity gives the other orthogonalities, including
$\langle v(o),v'(o)\rangle=0$ pointwise.
For one profile let $a,b$ be the two real diagonal readings on $u,v$,
and $z=\langle v,fu\rangle$, $w=\langle v',fu\rangle$.
The inner product is antilinear on the left. In frame order,
$$
 H_f=\begin{pmatrix}
    a&0&\bar z&\bar w\\
    0&a&-w&z\\
    z&-\bar w&b&0\\
    w&\bar z&0&b
 \end{pmatrix}.
$$
With the two pair matrices $J$ of
[Words §1](overlap_occupied_words_dec24.md) with the
[annihilation correction](overlap_occupied_words_erratum_dec28.md)
$X_i\Omega_+=0$, the six upper entries
of $H_f J$ in the order $12,13,14,23,24,34$ are
$(a,-\bar w,\bar z,-z,-w,b)$. Use $c,d',z',w'$ for the readings of
$g$, reserving $d$ for the physical period. The $12,34$ pairing
has positive sign, $13,24$ negative and $14,23$ positive. With
both orders, the result is
$$
 \begin{aligned}
  (\tau H_f)(\tau H_g)-\tau(H_fH_g)
    &=a d'+b c-2\operatorname{Re}(\bar z z'+\bar w w'),\qquad
         \tau=\tfrac12\operatorname{Tr}_{\mathbb C}.
 \end{aligned}                                                        \tag{2}
$$
This uses the actual ordered creator convention, checked in
[slotPair_eq](MagneticGrid/SlotPair.lean).

For $b u-zv-wv'$ its $f$-measurement is
$b^2a-b(|z|^2+|w|^2)$. Its unweighted squared norm is
$b^2+|z|^2+|w|^2$. By (1) and $b\ge1/8$,
$$
 |z|^2+|w|^2\le (a-1/8)b,\qquad
 |z'|^2+|w'|^2\le(c-1/8)d'.
$$
Apply the real four-coordinate Cauchy inequality and
$2\sqrt{(a-1/8)b(c-1/8)d'}\le(a-1/8)d'+b(c-1/8)$.
Consequently
$$
       (\tau H_f)(\tau H_g)-\tau(H_fH_g)
                  \ge(b+d')/8\ge1/32.                                 \tag{3}
$$
See [Compression](MagneticGrid/Compression.lean) and
[capture_pair](MagneticGrid/CapturePair.lean).
This argument uses the actual grid at every depth. No uniform
unique continuation theorem or limit of a chosen eigenbasis is needed.

## 3. Replacing the two slots at each root

In Pair §1 use the same reference vector $\mathsf G_N v_+$, source
matrix $C_{N,0}$ and scalar $u_0^P$. In particular the actual
bare coefficient per site is
$$
 a_N^4 h^{-2}
  \frac{L^{3N}}{\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j}
 \quad\text{on the signed bare bilinear}.
$$
There are two copies, hence the bare sign cancels. There is no
change of coupling or normalization on P. The two profiles on
the side $d$ are $f(\cdot/d),g(\cdot/d)$.

To use Pair §§2–4 when the supports wind round the torus, partition
each into a fixed finite sum by smooth nonnegative chart cutoffs.
For one label the short comparison is on its own lift, with a
constant seam rotation removed. The output estimate with the other
label in a different lift is unchanged: a connected list meeting
both supports has length at least their **periodic** separation
in lattice units. Thus Pair (5)–(6) hold with a fixed positive
rate depending on $K$. Lists long enough to leave a lift already
pay the support tail there. All equalities of constant local color
tests are invariant under the two separate changes of frame. Sum
the finitely many localized terms before applying (3). In particular
no individual choice of two chart pieces is required to have
a lower bound.

Write $b_0=\lceil(\log x)^2\rceil$. Use radial paths, for each
fixed displacement $z$ of length at most $C_L(1+b_0)$ choosing
the same coordinate order at every root. These paths define a
trivialization on the lifted short ball. The chord estimate for the
formal coefficients in Pair §4 only uses plaquette exchanges, so
these choices satisfy it. For any unit missing column $u$,
telescoping along the paths and using each of the four covariant
versions of Transfer (4) gives
$$
  \left(\sum_{\substack{o\\\mathrm{sites}}}
   \|T_{o,z}u(o+z)-u(o)\|^2\right)^{1/2}
                       \le C |z|_1/n,                                 \tag{4}
$$
where $T_{o,z}$ transports to the root. Every intermediate shift is
a permutation of sites and every partial transport an isometry.
For the vector actually read, $(1-H)u$, one adds at most
$\|Hu\|=\|(H-F)u\|\le C_L n^{-2}$ to the right, by $Fu=0$.
Its sup norm is at most $C_L n^{-2}$ by
[Pointwise (5)](overlap_magnetic_pointwise_dec28.md) and the
absolute bound on $H$.

For one fixed slot displacement the sum of absolute errors over
roots is at most $C_L n^2(1+b_0)/n$ by Cauchy–Schwarz.
Take all at most $C_L(1+b_0)^4$ displacements for that slot.
The coefficient sum per pair of roots is bounded in the normalized
units of Pair (8), so the erroneous slot can be bounded by the
maximum over displacements and then by their sum. The other three
slots cost $C_L n^{-6}$ and the other root sum $n^4$. Telescoping
the four replacements therefore costs at most
$$
  C_L (1+b_0)^4\, n^2\frac{1+b_0}{n}\, n^{-6} n^4
      = C_L(1+b_0)^5/n\ \longrightarrow 0 .                            \tag{5}
$$
The convergence follows from Pair (1). This replaces the use of
a sampled continuum frame in Pair §4.

All remaining errors use Pair §§2–4 with the same smallness tests.
In detail $n^{-2}/t\le S_x^{-1/4}$ at $t=x^{-1/2}S_x$ with
$S_x=\exp((\log\log x)^2)$. Thus the weak patch test, and the
error $C_{L,h}(1+b_0)^2 n^{-2}/t$ in the formal coefficients, hold.
The regular remainder has total cost at most
$C n^4 w(x)\le81 C S_x^{-1/2}$ with $w$ of Pair §2.
The single-column errors of Pair (8) have a coefficient tending to
zero uniformly in depth. The two-label error of Pair (6) is at
most $C a_0^8 n^4 e^{-c_K n/b_0}$. Every terminal word requires
at least four creations in $E$. Pointwise (5)–(6) therefore give
the $n^{-8}$ factor of Band (10) on each error before the two
root sums. Take the original $h$ larger than the bound in Band §5.
All constants are fixed before the last delay in $x$.

Reading the remaining flat two-slot coefficients gives
$P_3 U_0^o v_+=v_+$ by [Inverse (2)](overlap_division_inverse_dec24.md).
Each reading removes the original $h^2$. The coefficient in the
terminal matrix element, after the common scalar and gauge weight
and the single determinant $A(U)$ of Band (9) are factored out,
is exactly
$$
 a_0^8 h^{-4}
  \big((\tau H_f)(\tau H_g)-\tau(H_f H_g)+e_{x,N,U}\big),\qquad
     \sup_{N,U,\mathrm{A\ periods}}|e_{x,N,U}|\longrightarrow0 .       \tag{6}
$$
All compressions here use the finite paired frame. Take $x$ large
enough that the error is at most $1/64$. By (3) the real part
of the bracket is at least $1/64$.

## 4. Lower bound in the original units

Choose $0<c\le\min(\epsilon/192,1/5832)$.
In the paired
basis the determinant of the plus reading of $1+C_0$ is positive.
Its least singular value is at least $c/n$ on each occupied
direction, since $\|(1+C_0)v\|^2=\|v\|^2+\|C_0v\|^2$ for
$v\in\operatorname{ran}H$ and the projection has that lower
bound on $\operatorname{ran}F$. Its complex dimension is $6n^4-4$.
Thus $A(U)\ge(c/n)^{6n^4-4}$.
The sign and size are [ordered_volume](MagneticGrid/OrderedReading.lean)
with the input and output frames in their paired order.

For a single link use the four real components of the first
fundamental row. The chord equals their Euclidean distance.
Choose a component of modulus at least $1/2$ and its sign.
Bin each of the other three coordinates in intervals of length
$1/q$, retaining the upper endpoint. Two rows $(a,x),(b,y)$
in the same cell have $|a+b|\ge1$, so
$$
 (a-b)^2=\frac{((x+y)\cdot(x-y))^2}{(a+b)^2}\le4|x-y|^2 .
$$
Their squared chord is at most $15/q^2<16/q^2$. Open balls of
radius $4/q$ centered at one point in each nonempty cell cover
the group. All these balls have equal normalized Haar measure.
For $q=4n^4$ their number is at most $8(8n^4+1)^3\le5832 n^{12}$.
Thus a single ball has measure at least $1/(5832 n^{12})$
and the product patch has measure at least $(c n^{-12})^{4n^4}$.
This argument uses only [SphereCover](MagneticGrid/SphereCover.lean)
and [HaarVolume](MagneticGrid/HaarVolume.lean).

With the nonnegative
original marginal also off that patch, Pair §§1,3,5 give
$$
 \begin{aligned}
 e^{-u_0^P}\mathcal Z_P(f,g)
 &\ge e^{-C(1+x)n^4}(c n^{-12})^{4n^4}
             (c/n)^{6n^4-4}\,a_0^8 h^{-4}/64>0,\\
 0<c_x&\le e^{-u_0^P}\mathcal Z_P\le C_x.
 \end{aligned}                                                        \tag{7}
$$
The first line integrates the compensated gauge and stationary
factor, the original $a_0^8 h^{-4}$ and the single reduced determinant
times (3) with the error in (6). The second line uses Pair's separate
flat vacuum patch. The same compensation multiplies the two original
integrals. The transfer in Pair uses the common forest in
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
pp. 954–955, (118.15)–(118.17), Proposition 118.6 and Lemma 118.7,
with the adjoint substitutions of [Readings](overlap_occupied_readings_dec24.md).
Use the full two-label word with all shared variables until
its supports separate. No division by a charged-field vacuum occurs.

Fix this $x$ and its $d$. By Functional §§3–4 the original pair
has the same ordered limits in the common P quotient. Nonvanishing
§§1–2 give a constant on the connected complement of the diagonal,
so these separated supports are allowed. Section 3 there gives
$\xi=\xi_P$ by $|\xi_P-\xi|\le C r^{9/10}$ at shrinking radius $r$.
In the physical normalization $\varphi=\mathsf M_+$ of
[Algebra (13)–(14)](overlap_supercharge_algebra_dec25.md), the
separated value for $x_1\ne x_2$ therefore satisfies
$$
 \xi=\omega(\varphi(x_1)\varphi(x_2))
 \ge\frac{e^{-C(1+x)n^4}(c n^{-12})^{4n^4}
                 (c/n)^{6n^4-4}\,a_0^8 h^{-4}}
            {64\, C_x\,d^8
            \displaystyle\int_{[0,1]^4} f(y)\,d^4y
            \displaystyle\int_{[0,1]^4} g(y)\,d^4y}>0 .               \tag{8}
$$
Both integrals are positive by the plateaux. The two powers
$d^4$ come from the two physical spacetime integrations.
No limit $x\to\infty$ of this positive number is taken.

The bound (8) uses the interacting input of Pair, Functional and
Nonvanishing on their common selection. Its role in
[the physical implication](overlap_gap_application_dec27.md)
is the scalar hypothesis. Neither (8) nor the auxiliary singular
value in Transfer (13) is a numerical lower bound on the physical
invariant mass. There is no independent construction of the
physical continuum limits in this calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

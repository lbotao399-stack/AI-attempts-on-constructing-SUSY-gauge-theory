# A convergent subtraction on one spatial line for the chiral descent

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Input c823e756b17f2992a2f624d4ae4aea2df72680c0.
Adjoint overlap, after D08, D09 and F05.

## 1. Result

Use the selected zero-energy theory of Application §1 with
the hypotheses of the adjoint construction and its
[November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The pins for this argument are below. The regulator has periodic
$SU(2)$ links, spin antiperiodic on all four axes, one massless
adjoint Majorana half-overlap, trivial imposed center, zero
angle, the smooth collar, positive exponent, original orientation,
all saturated coefficients and a single physical denominator.
Take the depth limit first at fixed period. We work in the original
reconstructed space before decomposing it into pure sectors.

The critical short-distance step for the mass estimate is an
identity for the odd current times the chiral bilinear at the
two ends of a segment. In Descent §2 this step used a linear
extension of limits on radial coefficient functions. Such an
extension gives no bound as the theory varies. Here we obtain
the needed identity by **ordinary convergent integrals**, with
a bound on their tails. We only use Ring, Theorem 1 for
cohomology. Ring, Theorem 2, the finite parts in Descent §2
and an angular displacement calculation are unnecessary.

Use $\varphi$, $q$, $q'$, $a_\mu$ and $b_{\nu\mu}$ of Descent
(1)–(2). Thus $q$ and $q'$ are the two dotted variations in a
unit spin frame, of right weights $-1/2$ and $1/2$, respectively.
They annihilate $\varphi$ and satisfy $q^2=(q')^2=\{q,q'\}=0$.
Write
$$
 \begin{gathered}
   \zeta=-3/(2\bar r\,\mathfrak c\,\epsilon_{-+}),\qquad
   a_\mu=\zeta q'R_\mu,\qquad q a_\mu=\partial_\mu\varphi,\qquad
   \partial_\nu a_\mu-\partial_\mu a_\nu=q b_{\nu\mu}.
 \end{gathered}
 \tag{1}
$$
Here $R$ is the axial current, $\bar r\ne0$ the anomaly
coefficient and $\mathfrak c>0$ the coefficient of translation
in the algebra. Use $b$ from the explicit mixed primitive
and the spin-two primitive $B_*$ of Curl. We denote the
centered local spaces of Symmetry by $\mathcal Q_s$ and
adjoin the identity separately. All changes of frame below
are in the representations of Symmetry. In particular the
frame acts on the dotted variations too.

Let $w$ be a unit spatial direction. Around an arbitrary
center take $x,y$ at offsets $rw/2,-rw/2$, respectively.
Put
$$
 \Phi_r=\varphi(x)\varphi(y),\qquad
 U_{r,\mu}=a_\mu(x)\varphi(y)+\varphi(x)a_\mu(y) .
 \tag{2}
$$
The variable $r$ measures length in the fixed physical units
of Descent. Take $n=u z$ a future null direction normalized
by $n^0=1$ and perpendicular to $w$, with $z$ the plus dotted
polarization and $u$ the corresponding undotted polarization.
The subscript $n$ contracts the vector slot. We use the
boost fixing $w$ and the weights of Separation §2, with
$n$ of weight one.

**Theorem.** The separated value $\xi=\omega(\Phi_r)$ is
constant. There is a centered local coefficient $H_w\in
\mathcal Q_6$ and a $Y_w\in\mathcal Q_{11/2}$ such that for $0<r\le1$
$$
     H_w=qY_w,\qquad
     \Phi_r=\xi\,1+q\left(Y_w-\int_r^1 V_s^{\rm loc}\,\frac{ds}{s}\right)
                  +q\int_0^r(V_s-V_s^{\rm loc})\,\frac{ds}{s}.
 \tag{3}
$$
Here the first primitive in parentheses is local. The last
term is $O(r^{1-\eta})$ in the weighted form norm described
below for every $0<\eta<1$. This is the chiral relation on
each individual spatial ray before angular averaging. In particular
$v^2=\xi$ for the value $v$ of $\varphi$ in almost every
sector. At unit separation there is an identity
$$
        U_{1,n}=\partial_n K_w(z)+qZ_{w,n}
                          +\partial_n Y_w^{\rm high} .
 \tag{4}
$$
It has the following properties.

* $K_w(z)$ is linear in the plus polarization for each fixed
  $w$. The even $Z_{w,n}$ has boost weight two and is supported
  on the unit segment. Both are defined by local terms and
  integrals with a norm tail at zero bounded by $C_\eta
  b^{1-\eta}/(1-\eta)$ from $0$ to $b$, $0<\eta<1$,
  between sufficiently high powers of $1+H$. Here $H$
  without the subscript is the Hamiltonian. Enlarging the
  powers allows any fixed number of center derivatives,
  adjoints and supercharge variations.
* $Y_w^{\rm high}$ is an odd point field. All its spin
  types $(j_l,j_r)$ have $j_l+j_r\ge3/2$. This is enough
  for the estimate of its term in Separation (8), even
  when both spins are nonzero.
* The low-energy application of (4) is exactly the one
  in Descent §§4–5. We give the uniformity requirements
  in §5 below. In particular one can work in the full
  local quotient when solving for the primitives. A
  different inverse in each pure sector is unnecessary.

The proof is pre-gap. No assumption that $\xi\ne0$ is needed
for the identities. Its lower bound is needed when dividing
by $2v$ subsequently.

## 2. The radial identities and the subtractions

Let $\partial_\mu$ without a site label act on the center,
using $\partial_4=\mathrm i\partial_t$ on real-time fields
as after Operators (8), and write a dot for $d/d\log r$. In Descent (4) use
$d_1=rw/2$, $d_2=-rw/2$. Put $x_1=x,x_2=y$ and write a
site subscript where needed. Define
$$
 \begin{aligned}
 T_r&=\zeta \big(R_{1,d_1}\varphi(y)+\varphi(x)R_{2,d_2}\big),
              &V_r&=q'T_r,\\
 Z_{r,\mu}&=b_{1,d_1\mu}\varphi(y)+\varphi(x)b_{2,d_2\mu}
            +a_{1,d_1}a_{2,\mu}+a_{2,d_2}a_{1,\mu}.
 \end{aligned}
 \tag{5}
$$
At separated points,
$$
       \dot\Phi_r=q V_r,\qquad
       \dot U_{r,\mu}=\partial_\mu V_r+qZ_{r,\mu},\qquad
       qU_{r,\mu}=\partial_\mu\Phi_r .
 \tag{6}
$$
Indeed $q'\varphi=0$ makes $V_r$ the displacement primitive
in Descent (4). The odd product in each order in (5) supplies
the derivative of one scalar times the other descendant
and cancels the derivative in $\partial_\mu V_r$ on the
other scalar. This uses the minus sign in varying the
second factor of an odd product. There is no factor two
in (5) beyond the two displacements already included.
Vacuum expectations of $q$ variations vanish by Symmetry
and Sectors. This proves constancy on a ray. Rotations
give the same $\xi$ on every direction. It is equal to
the value in Application (2) on the selections there.

For clarity, (6) for point pairs can first be used with
a smooth center smear and with $r$ in a compact subinterval
of $(0,\infty)$. Differentiate ordinary separated functions,
or mollify at both sites and move the derivatives onto
the fields. These fields, including differentiated ones,
have point limits locally uniformly off the diagonals by
Expansion, Proposition 3 and Operators, Lemma 2. Integration
in $r$ gives the identities in distributions and then
on compact pieces. For the spatial real-time forms one
can use the energy transfer decomposition of Descent §3
on the same compact pieces, also for the differentiated
fields. The intermediate high bands are summable by
arbitrary inverse powers from spacelike separation. Thus
the identities integrated between positive endpoints
hold between energy powers, enlarged by fixed amounts
for the derivatives. This step uses no estimate as
$r\downarrow0$.

### Which orders to retain

For a small fixed $r_0\le1$ use the local approximations
of Expansion, Theorem 1 and Energy (20), with the scalar
expectation included. Denote them by a superscript
$\mathrm{loc}$. Use the equivariant approximation in the
quotient. Average it also with the copy obtained by swapping
the two sites, including the graded order of the letters.
For charge modulo four one can project by the four character
averages. All these operations preserve the estimates of
Energy (5) and Expansion (2). Put all local approximations
equal to zero on $r_0<r\le1$ for the radial integrals.
Write $\sigma$ for the sum of the dimension bounds on the
two factors, $m$ for the explicit power from the displacement
and $\varpi$ for the order retained.
$$
 \begin{array}{c|ccc|c}
       &\sigma&m&\varpi&\varpi+1-\sigma+m\\ \hline
     \Phi_r &6&0&6&1\\
     U_{r,\mu}&13/2&0&13/2&1\\
     T_r &6&1&5&1\\
     Z_{r,\mu}&7&1&6&1
 \end{array} \tag{7}
$$
Both types in $Z$ have the same $\sigma$, since
$4+3=7/2+7/2=7$. In particular take
$$
       V_r^{\rm loc}=q'T_r^{\rm loc}.
 \tag{8}
$$
This choice has two useful features. The local derivative
of $V$ is of dimension at most $13/2$, and $qV_r^{\rm loc}$
is independent of the two dotted basis vectors with fixed
oriented area. Indeed the dependence is through their
exterior product by the algebra of $q,q'$. A general
choice of local approximant for $V$ would require checking
that second property separately.

For a form $B$ write
$$
      \|B\|_l=\|(1+H)^{-l}B(1+H)^{-l}\|.
$$
For $F=\Phi,U,T,V,Z$ we have
$$
    \|F_r-F_r^{\rm loc}\|_l\le C_\eta r^{1-\eta},
             \qquad 0<r\le r_0 .
 \tag{9}
$$
This follows from (7) and Energy (5). The charges commute
with the Hamiltonian and cost at most a fixed multiple
of $H^{1/2}$. Center derivatives cost at most one energy
power by the spectrum condition. Thus (9) includes (8)
and the additional fixed operations of §1 by increasing
$l$. The corresponding estimates beside arbitrary separated
Euclidean words follow from Expansion (2). For a derivative
use a smooth test on the center and integrate by parts.
For a variation insert the fixed current shell of Symmetry
(1)–(2) surrounding both sites, with a strict margin from
the word outside. Two variations use nested shells.
One can decrease $r_0$ for a particular detecting word as
needed for this argument. This only shortens the interval
where the error estimate for that word is used. The
definition of the local subtractions stays fixed.

In particular, putting
$$
 \mathcal V_w=\int_0^1(V_r-V_r^{\rm loc})\,\frac{dr}{r},
 \qquad
 \mathcal Z_{w,\mu}=\int_0^1(Z_{r,\mu}-Z_{r,\mu}^{\rm loc})
                                                    \,\frac{dr}{r},
 \tag{10}
$$
the omitted norms below $b\le r_0$ are bounded by
$C_\eta b^{1-\eta}/(1-\eta)$. Ordinary integrals on compact
subintervals suffice. For example take weak integrals of
the bounded weighted forms on those intervals and use
(9) to obtain convergence in norm at zero. On the upper
interval the compact estimates after (6) apply.

## 3. Two local limits and their spin content

In $\mathcal Q_6$ and $\mathcal Q_{13/2}$, respectively,
form the vectors
$$
 \begin{aligned}
   H_w(b)&=\Phi_b^{\rm loc}-\xi\,1+
                       \int_b^1 qV_r^{\rm loc}\,\frac{dr}{r},\\
   G_{w,\mu}(b)&=U_{b,\mu}^{\rm loc}
         +\int_b^1(\partial_\mu V_r^{\rm loc}
                           +q Z_{r,\mu}^{\rm loc})\,\frac{dr}{r},
                   \qquad 0<b\le r_0 .
 \end{aligned}
 \tag{11}
$$
There is no identity coefficient in either. The first
expectation is subtracted explicitly, $U$ is odd and
all variations of single fields have zero scalar by
Symmetry, Theorem 2. The orders in (7) and (8) give the
indicated spaces, with derivatives included.

**Lemma 1.** The vectors in (11) have limits $H_w,G_{w,\mu}$
with errors $O(b^{1-\eta})$ at fixed $\eta$ in the local
quotient norms. They obey
$$
 \begin{aligned}
   qH_w=q'H_w&=0, & qG_{w,\mu}&=\partial_\mu H_w,\\
   \Phi_1&=\xi\,1+H_w+q\mathcal V_w,&
   U_{1,\mu}&=G_{w,\mu}+\partial_\mu\mathcal V_w+q\mathcal Z_{w,\mu}.
 \end{aligned} \tag{12}
$$
The first line holds in the local spaces. The second
holds in weighted forms for spatial $w$.

*Proof.* Choose finitely many separated tests detecting
the local spaces through dimension seven. These exist
by their definition in Symmetry §1. Include the scalar
coordinate by testing against the empty word if needed.
One can split a center test by a finite partition into
small balls, and keep the same separating property by
using all pieces. Each then admits the shells used
in §2.

Subtract (11) at $b$ and $b'$, $0<b<b'$. Test beside
one such word, with $b'$ small enough for that word.
By (6) the difference is bounded by the two errors at
the endpoints plus the integral of the errors in the
derivative on $[b,b']$. For instance the first difference,
with $E^F=F-F^{\rm loc}$, is
$$
             -E^\Phi_b+E^\Phi_{b'}-
                           \int_b^{b'} qE^V_r\,\frac{dr}{r}.
$$
By (9) and the Euclidean tests after it the bound is
$C_\eta(b')^{1-\eta}(2+1/(1-\eta))$. Invert the fixed
finite detecting matrix on its image. This gives the
asserted Cauchy property in the coefficient spaces.
Applying $q,q'$ to $H_w(b)$ removes the integral by
(8) and nilpotence. The actual $\Phi_b$ is closed for
both. The remaining errors vanish on all separated
tests. In $qG_{w,\mu}(b)-\partial_\mu H_w(b)$ the
integrals cancel and the error at $b$ again tends to
zero by (6). The quotient definition proves the first
line of (12).

For the second line integrate the real-time (6) from
$b$ to one. Split the two resulting integrals as in
(11) and (10). Use (9), the tail estimates for (10)
and continuity from the finite-dimensional local spaces
to weighted forms, by Energy (6) and the spectral
decomposition into dyadic bands. More explicitly the
norm on two bands below $E\ge1$ costs $C E^K$ by (6)
with heat time $1/E$. Weighting both sides with
$l>K+1$ makes the double series absolutely convergent.
This proves the lemma. $\square$

### Symmetries of these two limits

In the following spin counts the rotations act on the
**local coefficients**, where the compact form
$\mathrm{Spin}(4)=SU(2)_l\times SU(2)_r$ is available.
Only the tested offsets need to be spatial. All local
maps in (11) are restrictions of the equivariant maps
on Euclidean offsets. This follows for (8) with the
frame transformed too. In taking the limits it suffices
to keep identities under the stabilizer of $w$ and
under maps taking $w$ to $-w$, so no nonspatial
operator limit is required.

1. $H_w$ has charge zero modulo four and is independent
   of the dotted frame. The latter follows from (8).
   It is invariant under the stabilizer of $w$, a conjugate
   of the diagonal $SU(2)$. It has only spins $(j,j)$
   by the tensor product rule. Moreover $H_{-w}=H_w$.
   Indeed exchanging the sites leaves $\Phi$ and $T$
   unchanged, including the displacement attached to
   each site, and the local maps respect this exchange.
   The left central element $(-1,1)$ takes $w$ to $-w$.
   Thus $j$ is integral. The left scalar component is
   a full scalar and is independent of $w$ by covariance.
2. $G_{w,\mu}$ has only half-odd-integral left spin.
   It is also even in $w$, since both odd orders occur
   in (5) with the factors in their assigned order.
   Under $(-1,1)$ the free vector index gives a minus
   sign. The dotted frame contributes no sign under
   this element. The formula for $b$ in Descent (2)
   transforms as a two-form with this frame transported.
   In particular the mixed terms there contain two
   undotted slots before the vector contractions. These
   statements pass through the equivariant local maps.
3. At fixed $w$, $H_w$ has boost weight zero. The
   contractions $V_r$, $Z_{r,n}$ and $U_{r,n}$ have
   weights $1/2,2,3/2$, respectively. In (5) $R_w$
   has weight zero, $a_w$ has weight $1/2$ and $a_n$
   has weight $3/2$. For $b_{wn}$ the two transverse
   components are the weight-two primitive in Curl
   and the mixed term with its highest undotted index,
   as in Descent (2). The same weights hold for their
   local subtractions by intertwining the stabilizer
   of $w$ and hence its complexified Lie algebra. In
   particular $\mathcal Z_{w,n}$ has weight two and
   $G_{w,n}$ weight $3/2$. For (10) this also follows
   by first keeping a positive lower endpoint and
   using (9) for a fixed boost, which changes the energy
   weights by bounded factors by the spectrum condition.

## 4. Solving for the primitives

Split $H_w$ by left spin and right weight for the chosen
frame. The projection onto each such space stays closed,
since $q$ preserves left spin and shifts the right weight
by $-1/2$. For every $j>0$ use Ring, Theorem 1(a). For
$j=0$ use Theorem 1(b) there. This is where the neutral
charge, dimension six and right weight zero in part 1 above
are needed. Hence
$$
                  H_w=qY_w,\qquad Y_w\in\mathcal Q_{11/2}.
 \tag{13}
$$
The primitive can be taken with the same left spin and
the weight raised by $1/2$. Resolve also the left Cartan
generator in the boost frame. Since $q$ has left spin
zero, it intertwines the left action. We may therefore
take $Y_w$ of boost weight $1/2$. Equivalently project
any solution onto that weight, since $q$ lowers it by
$1/2$. This last projection alone does not impose
linearity in $z$, which we address next.

By fermion parity and integral left spin, every spin
type of $Y_w$ has half-odd-integral right spin. The
only type with $j_l+j_r<3/2$ is $(0,1/2)$. To solve
on the whole left scalar component in (13), first fix
one oriented dotted frame and choose a solution of
right weight $1/2$. For another unit frame transport
that solution by the dotted $SU(2)$ action. This solves
the equation because the scalar datum is independent
of $w$ and of the frame, and $q$ transforms with the
frame. On **each copy** of spin $1/2$ the transported
highest vector is linear in the plus column $z$. The
components of higher right spin need no such property.
Write the result as
$$
                Y_w=Y^{\rm low}(z)+Y_w^{\rm high}.
 \tag{14}
$$
This makes the choice of the low term simultaneous
for all the frames used for gradient recovery.

The field $G_{w,n}-\partial_nY_w$ is closed by (12).
It belongs to $\mathcal Q_{13/2}$ and has only
half-odd-integral left spin. Indeed a center derivative
tensors the integral left spins with spin $1/2$.
Apply Ring, Theorem 1(a) again to obtain
$$
     G_{w,n}-\partial_nY_w=qD_{w,n},\qquad
                               D_{w,n}\in\mathcal Q_6 .
 \tag{15}
$$
The left side has boost weight $3/2$, so take the
weight-two component of the solution. Thus the even
primitive required here has the correct boost law
without solving a cohomology problem for an angular
one-form.

The second line of (12) now gives (4) with
$$
     K_w(z)=Y^{\rm low}(z)+\mathcal V_w,\qquad
     Z_{w,n}=D_{w,n}+\mathcal Z_{w,n}.
 \tag{16}
$$
The integral $\mathcal V_w$ is linear in $z$ by (5),
(8), since the same $T$ is used in every frame.
Subtract $q\int_r^1 V_s\,ds/s$ from the formula for
$\Phi_1$ in (12) to get (3), with its indicated sign.
The tail estimate is (9) and the integrability at zero.

For a pure sector, Sectors, Theorem 4 gives the product
value $v^2$ for the two chiral fields at separated sites.
Use (3) with the energy bounds after decomposition.
Every variation of a local field has vacuum value zero
and the last term is $O(r^{1-\eta})$. It suffices
to use a countable sequence of spatial distances tending
to zero. Hence $v^2=\xi$ almost everywhere. In particular
the scalar in the local relation is the one of the
untwisted theory. There is no change of subtraction in
the sector.

### The energy estimate with the extra spin types

For any component of an odd point field of type
$(j_l,j_r)$, put $j=j_l+j_r$. On a shell of transfer
radius $Es$ between the bands $P_{EL}$, $EL$ sufficiently
small and $0<s\le cL$, Separation (7) gives a bound
$C(EL)^{j+1}(s/L)^{3/2}$. To see that all components
are covered, on each transfer patch use the extreme
components for the allowed axes. The extreme projections
on spatial spins $|j_l-j_r|,\ldots,j_l+j_r$ in Separation
§2 are strictly positive, and the orbit on an open set
spans by analyticity. Use finitely many axes and patches
for each of the finitely many types. If there are
multiplicities, do this in each copy. For a bounded choice
of the local vectors in (14) the whole high term therefore
satisfies
$$
   \big\|P_{EL}(\partial_n Y_w^{\rm high})_{Es}P_{EL}\big\|
                     \le C\, Es (EL)^{5/2}(s/L)^{3/2} .
 \tag{17}
$$
The derivative costs $C Es$ as a smooth shell multiplier.
Here $L$ in the energy subscripts is the band parameter,
independent of the lattice step ratio. At fixed $L,s$ the same finite spanning
argument applies to Separation (5) and to its timelike
strict vacuum version. The factor there is $(Es)^{j+1}$
in the limiting bound. Counting both derivatives, one in
(17) and one from curl recovery, and dividing by $E^{9/2}$,
the case $j=3/2$ costs at most $Cs^{9/2}$ and all larger
$j$ give zero in the limsup. With vacuum input and timelike
output the limit is zero in every case. This supplies
the high-spin term of Separation (10) as well as (9).
The possible dependence of the high term on $w$ causes no change
to (17). It is estimated separately for every chosen
frame. Only $K_w(z)$, the term discarded as a gradient,
has to be linear on each circle.

Finally, (10) and the point and separated terms in (16)
have the required support and graph estimates. On
$[b,1]$ the argument of Descent §3 applies also to their
adjoints and variations. On $(0,b)$ use (9) after center
time smearing. For example, for output energy $2^i$ and
input energy $2^j$, the weighted error costs at most
$C_\eta b^{1-\eta}2^{l(i+j)}$ in the unweighted block
with $l$ fixed. When $i>j+2$, integration by parts in
common time gains $C_m2^{-mi}$ for every $m$. One can
use a smooth transfer multiplier equal to the transform
of the time test on that difference interval and supported
away from zero there. Its inverse-transform $L^1$ norm
has this bound by rescaling. When $i\le j+2$, a large
enough graph power on the input suffices. Summing the
blocks gives convergence to any prescribed output graph
power with a fixed higher input power. The same argument
works with extra translations on compact sets and on
adjoints. This proves the support assertion by first
mollifying in arbitrary slight enlargements at positive
$b$, then letting $b\downarrow0$. The integrated operators
inherit graded locality at a strict margin. All point
counterterms act at the center. This completes the proof
of the theorem.

## 5. Dependence on the theory

We give a sufficient criterion for uniform use of this
argument. It concerns data in the original space only.
Fix finitely many transfer frames and the exponents in
the estimates above. Suppose the following hold for a
family.

1. The point, compact separated-product and expansion
   bounds used in (7)–(10) are common, with a common
   $r_0$. This includes the finitely many extra operations
   used above, the boost matrices on the finite-dimensional
   spaces and the coefficients of (1) and of its primitives.
   Require bounded inclusions at the fixed local orders and
   bounded center derivatives there, in particular
   $\partial_\mu:\mathcal Q_{11/2}\to\mathcal Q_{13/2}$
   for (15). In the inherited reference norms these are the
   inclusions of the filtered spaces and the induced maps
   $-e_\mu$ of Symmetry §1.
2. In bounded local coordinates the separated tests in the
   proof of Lemma 1 admit bounded left inverses. The tests
   can differ among finitely many charts, with a common
   positive margin. Include the upper bounds on the test
   values at one sufficiently small fixed $b$ in (11),
   and on (9) with those tests.
3. The local spaces through dimension seven with their
   charge sectors, spin decompositions and $q$ maps have
   relatively compact matrices in these coordinates.
   At every limit the decompositions have the same
   dimensions and Ring, Theorem 1(a),(b) holds in the
   sectors used in (13) and (15).

Then (3)–(4), (9), (10), (17) and the support and graph
approximations just proved have common bounds. In (3)
this means a bound for $Y_w$ and for the error after the
local subtraction. It need not bound the possibly divergent
integral of the local coefficients as $r\downarrow0$.

In fact Lemma 1, starting at that fixed $b$, bounds $H_w$
and $G_{w,\mu}$ in these coordinates. For the primitive
issue, in a middle sector from (13) or (15) write
$$
                 A\xrightarrow{d}B\xrightarrow{e}C
$$
for the three weights and dimensions linked by $q$.
One may take the left spin and the right weight projections
and impose the appropriate charge. The maps satisfy
$ed=0$ and $\ker e=\operatorname{im}d$ at each point and
at each limit. Use orthonormal bases, or uniformly equivalent
inner products. The operator
$$
                    D=dd^*+e^*e
 \tag{18}
$$
on $B$ is positive definite. A vector in its kernel is in
$\ker e$ and orthogonal to $\operatorname{im}d$. Its lowest
eigenvalue stays positive by compactness, ignoring zero
spaces. On $\ker e$ the operator $d^*D^{-1}$ is a right
inverse of $d$, since both terms of $D$ preserve $\ker e$
and $e^*e$ vanishes there. The left and right weight
projections used after the inversions are uniformly bounded
in the compact form. This proves the criterion. In particular
one does not need a bound for a linear extension of limits
on functions of $r$, or local coefficient inverses in
degenerating pure sectors. On one fixed theory the three
conditions are automatic under the inputs above. They are
additional checks for a varying-coupling application.

## Input revisions

All entries are Git blobs at the input commit. Earlier
results are used with their stated hypotheses. For Descent
we use the separated algebra and the estimates on compact
pieces, independently of its finite-part construction.

| Source | Use | Blob |
|---|---|---|
| [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md) | §§1–3 | 73c0755ff6ccb44c5aed0196ce2dcff814558b8f |
| [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) | Theorems 1–3 | 3d37f7dc1b91786a7556e9a66f32785911267f97 |
| [Operators](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md) | (5)–(9), §§5–7 | 5fdc4007b02847b5bae766d53876d553a19fee4e |
| [Sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) | Theorems 3–4, (6) | 6796a9758621aeedf3eb7ae0f3dc992f681d19de |
| [Expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md) | Theorem 1 and Proposition 3 | d30933e9051322c756825cefb24e514532ac7276 |
| [Energy](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md) | (4)–(6), (20), §6 | f372b94642123f4cdaf66743b9c0386515359e29 |
| [Ring](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md) | §1, Theorem 1 | 4629843c811d36c8e112872260f01e1b62331204 |
| [Curl](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md) | §1, Theorem 1 | f37f07a161c5b09b9a96e44e9a544a7c2a681d17 |
| [Descent](gap_separated_descent_dec27.md) | (1)–(4), §§3–5 | a046b43518cbd0b8e5e67475ab84aad0e2a076db |
| [Separation](gap_curl_locality_dec27.md) | (2)–(10) | 245ece04edc5cc37323482d22c8e54d2e7b28239 |
| [Uniform](../overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md) | §1 | a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052 |
| [Sector argument](gap_sector_dec27.md) | §§1–3 | 83446d92ef8b538238f644477c7d1870041ae275 |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.

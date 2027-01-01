# A local fourth-power bound for the selected line and the full low projection

Issue [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655).
Independent D11 supplier. Human operator Renko6626. Calculation by
OpenAI Codex (subagent /root/flat). This is a paper proof on the original
closed support. The array, radii, singular line at a tie and events can
depend on the links. Exterior curvature needs no extra bound.

## 1. What is being localized

Use main 2132234d97c878a75827fbc268fe8642d228f42d,
[D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L80),
[sources (16)](../../overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L207)
and the [regulator](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md#L19-L65).
Local suppliers under overlap_formal_center_sector_20261230 are

* Q, first_quartet_integral at 4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf,
  local.md (L1),(L2),(L4) and averages.md (A2)–(A3).
* O, actual_higher_saturation_budget at 16d3c3388c4ee82517a573a7b65eded3f7df2d18,
  Opening.md §§1–5, in particular (O6),(O8),(O9).
* P, actual_opening_complement_coverage at cc1a98cb0bf3acd4e94a3350f78aa874ed9bbe9c,
  Payment.md (P4)–(P9), Coercivity.md §§1–2 and Rough.md (R7).
* L, actual_one_link_opening_coverage at f307b2962259547cec44d6081b84733c9f452b2d,
  Local.md (L2), Flat.md (F1)–(F3).

Use $V=N^4$, even equal sides, periodic fundamental $SU(2)$ links,
four AP seams, adjoint shifts $T_\mu$, mass-one Hermitian Wilson $H$,
$\Pi=(1+\operatorname{sign}H)/2$, $Q_+=(1+\Gamma)/2$ and
$D=Q_+\Pi+(1-Q_+)(1-\Pi)$. Order the massless singular values
$\sigma_i$ once per skew pair and put $H_j=\prod_{i>j}\sigma_i$.
For P (P9) take $B=0$, $s=\sigma_2$, $j=1,2$,
$d\mu_0=g_0\,dU$ with the original product of face weights and
probability Haar. Then $H_0=c_0=\operatorname{Pf}(CD)$,
$C=\mathrm{spinJ}^{-1}\Gamma$, in the single Majorana positive
exponent orientation. The pointwise argument also works on any
supported background with its own corrected faces. No flux laws are
identified.

On O's domain $\mathcal D$ use the actual selected right line $S$
and left space $T$, with their prescribed measurable choice at ties,
including all excess left null directions. Write $s=\sigma_{h+2}$
in general. As in P/Coercivity use isometries $U,Z$ onto these spaces
in projection order, $U$ in $\Pi$, $Z$ in $Q_+$, regardless of which
is the domain of the tall map. Put
$$
 \rho(x)=\operatorname{tr}(S_{xx}+T_{xx})
        =\|U(x)\|_{\rm HS}^2+\|Z(x)\|_{\rm HS}^2.
$$
Then $\sum_x\rho(x)=4+2h$. With $M=Z^\dagger U$, Q (L1) gives
$$
 DU=ZM,\qquad D^\dagger Z=UM^\dagger,\qquad \|M\|=s .             \tag{LZ1}
$$
Indeed $Q_+U$ and $\Pi Z$ lie in the indicated spaces by the paired
singular decompositions in either orientation. Both vanish at $s=0$.
This uses no inverse or choice of a derivative of a tied line.

Use periodic maximum-coordinate distance $d$, balls $B_R(x)$ and
$k_j(x,y)=(1+d(x,y))^{-j}$. For each positive elementary face $f$
write $p(f)$ for its base and $\omega_f=\|1-\operatorname{Ad}U_f\|$.
We test the curvature using the local potential
$$
 \mathcal K(x,R)=\sup_z\sum_{f\subset B_R(x)}
                     k_2(z,p(f))\,\omega_f .
$$
All constants below are independent of the field and side. There
are $c_*,b,C>0$ such that, for $1\le R\le N/16$,
$\mathcal K(x,R)\le c_*$ and $sR\le c_*$,
$$
 \boxed{\displaystyle
 \rho(x)\le C R^{-4}\sum_y e^{-b(d(x,y)-R)_+}\rho(y).}            \tag{LZ2}
$$
With the same curvature hypothesis, for every $0\le t\le1$,
$$
 \boxed{\displaystyle
 \operatorname{tr}\big[\mathbf1_{[0,t]}(|D|)\big]_{xx}
                 \le C(t^4+R^{-4}).}                             \tag{LZ3}
$$
The full complex multiplicity is used here. In particular (LZ3)
has no factor counting the dimension of the low space.

The [pinned local form](../../overlap_adjoint_20261205/plaquette_low_mode_count.md#L11-L35)
$L=\sum_\mu(1-\operatorname{Re} T_\mu)\le14D^\dagger D+W$,
with $W$ thirty times the nearby maximum face chord, applies with
flat AP signs and adjoint transport. For example, on a cutoff
$\chi$ supported in an $R$-ball with Lipschitz constant $C/R$,
it bounds the covariant gradient squared of $\chi U$ by
$C(s^2+R^{-2}+\sup_{\mathrm{supp}\chi}W)$ using (LZ1) and the
summable commutator kernel below. The argument giving (LZ2)–(LZ3)
uses the first-order equation directly. The two powers of distance
in $\mathcal K$ arise from two successive kernels of order three.

## 2. Averaging local frames

Fix $y\in B_R(x)$ with $r=R-d(x,y)$ large. Work in the lifted
integer cube $B_r(y)$, which embeds in the torus. Pick a root $o$
uniformly on its vertices. Transport each color space to $o$ by
a digital straight path from $o$ to $v$. In each coordinate with
nonzero displacement of magnitude $n_i$, take its directed steps
at times $1/n_i,\ldots,n_i/n_i$, merging the lists in increasing
time and breaking ties by coordinate number. Each prefix stays
within two steps in maximum distance of the straight segment at
that time. Use only the adjoint links for this frame, extend by the
identity outside, and keep the AP signs on the same hops as in the
free operator $D_0$. A central background sign does not affect the
transport. Denote the resulting adjoint link errors from identity by
$\delta_o(e)$.

For a nearest-neighbor edge from $v$ to $v'$ inside the cube,
$$
 \mathbb E_o\,\delta_o(e)
       \le C\sum_{f\subset B_r(y)} k_3(v,p(f))\,\omega_f.          \tag{LZ4}
$$
Here the expectation is just a finite average of gauges at one
field. To prove it, call the differing coordinate $j$. The longer
path uses one more step in that coordinate. Append this step to the
shorter path. All other-coordinate events have identical order.
Before each such event of time $t$ the number of preceding $j$-steps
has to increase by zero or one, since the two counts round $n_j t$
and $(n_j+1)t$ with the same tie convention. The count for zero
steps is zero. Move the $j$-steps earlier by adjacent swaps, processing
the other events in order. Each crossed event costs one plaquette
chord by telescoping unitary transports. The interchanged steps are
within bounded distance of the segment, the rectangles stay inside
the cube, and a face is used at most once since each crossed step
advances a monotone non-$j$ coordinate through a distinct layer.
Thus we need only the probability that $p(f)$ lies within fixed
distance of the segment from $v$ to $o$.

For $m=d(v,p(f))$ larger than a fixed constant, possible roots lie
in a cone of aperture $C/m$ around the direction of $p(f)-v$ and
have distance at most $2r$ from $v$. This cone is contained in a
cylinder of length $Cr$ and radius $Cr/m$. Enlarge it by unit
cubes to count at most $Cr(1+r/m)^3$ lattice points. Dividing by
the number of roots gives $C(1+m)^{-3}$ since $m\le2r$.
For bounded $m$ increase the constant. This proves (LZ4).

## 3. The free inverse and a local maximum estimate

In site block norm,
$$
 |D_0^{-1}(z,v)|+|(D_0^\dagger)^{-1}(z,v)|\le C k_3(z,v).         \tag{LZ5}
$$
The free AP grid misses zero. In the notation of L/Flat (F1) its
inverse symbol is smooth away from zero, bounded by $C/|p|$ there,
with derivative order $j$ bounded by $C_j |p|^{-1-j}$ near zero
by differentiating the inverse. As in P/Rough (R7), use smooth
dyadic annuli of radii $\lambda$ down to order $1/N$. An annulus
has $O(V\lambda^4)$ samples and order-six finite differences cost
$C N^{-6}\lambda^{-7}$. Summing by parts along the largest
separation coordinate gives the kernel bound
$C\lambda^3(1+\lambda d(z,v))^{-6}$. This uses
$|1-e^{2\pi i m/N}|\ge4|m|/N$ for $|m|\le N/2$ and includes the
trivial estimate at zero separation. The smooth exterior piece
obeys the same bound at scale one. The core has boundedly many
samples of size $O(N)$ and costs $C N^{-3}$. Summing proves (LZ5).

Use $\mathscr D=D$ or the self-adjoint operator
$$
 \mathscr D=\begin{pmatrix}0&D^\dagger\\D&0\end{pmatrix}.
$$
The latter is $\operatorname{diag}(D,D^\dagger)$ with the two
block rows interchanged. Its free inverse has the corresponding
column swap, so (LZ5) applies with unchanged bounds. The swap is
unitary at each site and commutes with all scalar cutoffs and
root frame changes on both copies. In any root frame write
$\mathscr D_o$ for it and $\mathscr D_0$ for its free counterpart.
The uniform sign gap and the nearest-neighbor resolvent estimate
L (L2) imply
$$
 \begin{aligned}
 |\mathscr D_o(v,u)|&\le C e^{-c d(v,u)},\\
 |(\mathscr D_0-\mathscr D_o)(v,u)|
 &\le C\sum_e e^{-c d(v,e)}\delta_o(e)e^{-c d(e,u)} .
 \end{aligned}                                                     \tag{LZ6}
$$
Indeed conjugating by an exponential of small fixed slope bounds
each resolvent block at integration parameter $t$ by
$C e^{-c d}/\sqrt{1/2+t^2}$. The resolvent difference has one
changed hop, and the resulting product is integrable. For the
first line use the same argument with bounded link errors and
the exponentially local free overlap (also from its gapped smooth
analytic symbol, or the regulator's finite-range approximants).
Use the nearer endpoint for edge distances.

Suppose $Y$ is an isometry satisfying
$\mathscr D Y=Y B'$ with $\|B'\|\le t$, and put
$m(v)=\|Y(v)\|$ in **operator norm**. Let
$\Omega(v)=e^{-b_0(d(x,v)-R)_+}$ for a sufficiently small fixed
$b_0>0$. We prove
$$
 m(y)\le C r^{-2}\|\Omega Y\|
     + C\left(t\,r+\mathcal K(x,R)+r e^{-cr}\right)
          \sup_{B_{r/2}(y)}m .                                    \tag{LZ7}
$$
Choose $\chi$ equal to one on $B_{r/4}(y)$, zero outside
$B_{r/2}(y)$, with Lipschitz constant $C/r$. Writing $Y_o$ in the
root frame, apply the free inverse at $y$ to
$$
 \mathscr D_0\chi Y_o=
  (\mathscr D_0-\mathscr D_o)\chi Y_o+
       \chi Y_o B'+[\mathscr D_o,\chi]Y_o .
$$
Take operator norms before averaging over $o$. The left side
after inversion has norm $m(y)$ for every frame. The middle term
costs $C t\,r\sup_{B_{r/2}(y)}m$ since $k_3$ sums to $O(r)$ on this
ball.

For the last term the commutator times $\Omega^{-1}$ has
$2\to2$ norm $O(1/r)$ by exponential row and column sums.
The kernel includes $\chi(u)-\chi(v)$, so one index is in
$B_{r/2}(y)$ and the extra weight at the input costs at most
$e^{b_0 d(u,v)}$. On output in $B_{r/8}(y)$ the kernel also
requires separation at least $r/8$, gaining $O(e^{-cr})$.
The row of the free inverse has bounded $\ell^2$ norm and costs
$O(1/r)$ in that norm outside $B_{r/8}(y)$ by (LZ5).
The total cost is $C r^{-2}\|\Omega Y\|$ because multiplication
by the root frame is unitary and commutes with $\Omega$.
In particular no sum over columns has entered.

For the first term, sum (LZ6) against (LZ5). Convolving $k_3$
with exponential decay preserves its bound up to constants.
Edges outside $B_r(y)$ or crossing its boundary cost
$C r e^{-cr}$ times the local supremum by the cutoff separation,
using $\delta_o\le2$. The remaining cost divided by that supremum
(or estimated directly as its multiplier when it is zero) is
bounded after averaging by
$$
 C\sum_{v\in B_r(y)} k_3(y,v)
      \sum_{f\subset B_r(y)} k_3(v,p(f))\,\omega_f
   \le C\mathcal K(x,R).
$$
Indeed $\sum_v k_3(y,v)k_3(v,z)\le C k_2(y,z)$ uniformly.
Within half the separation of one endpoint bound the other
kernel by $C(1+d(y,z))^{-3}$ and sum the first, and on the rest
apply Cauchy–Schwarz to the two square tails. This proves (LZ7).

Take $y$ maximizing $(R-d(x,y))_+^2m(y)$. For positive maximum,
$m$ on $B_{r/2}(y)$ is at most $4m(y)$. For $r$ above an absolute
constant and $tR,\mathcal K(x,R)\le c_*$ small, absorb the last
term of (LZ7). For smaller $r$ simply use $m(y)\le\|\Omega Y\|$.
Comparing with the center yields
$$
                 \|Y(x)\|\le C R^{-2}\|\Omega Y\|.                 \tag{LZ8}
$$
For (LZ2) use the self-adjoint block operator. By (LZ1),
$$
 Y=\operatorname{diag}(U,Z),\qquad
 B'=\begin{pmatrix}0&M^\dagger\\M&0\end{pmatrix},\qquad
 \mathscr D Y=
 \begin{pmatrix}0&D^\dagger Z\\DU&0\end{pmatrix}=YB',
 \qquad \|B'\|=s .
$$
This also holds for rectangular $M$. Square (LZ8), use the
bounded site dimension and bound
$\|\Omega Y\|^2$ by the squared Hilbert–Schmidt norm.
For (LZ3) use $\mathscr D=D$ and take $Y$ onto the full low space, invariant by normality
with $\|B'\|\le t$. Use $\|\Omega Y\|\le1$ and
$\|Y(x)\|_{\rm HS}^2\le12\|Y(x)\|^2$. Shrink $R$ to
$\min(R,c_*/t)$ when necessary, using the trivial bound 12 if
the new radius is less than one. The potential only decreases.
The proof also applies with an arbitrary choice of the line in a tie.

## 4. Adaptive arrays and the hard spectrum

At a positive link mark $e$ based at $x_e$ let $K_e$ be Q's
fixed exponentially decaying site weight (using graph distance),
$a_e=\|K_e S\|_{\rm HS}$ and $b_e=\|K_e T\|_{\rm HS}$.
Count different axes separately. For any field-dependent sublist
$I$ of marks choose radii $1\le R_e'\le N/16$ satisfying
$\mathcal K(x_e,R_e')\le c_*$ and $sR_e'\le c_*$. The prime
distinguishes these radii from the opening costs $R_e$ of Q.
Define
$$
 \mathcal A(I)=\sup_y\sum_{e\in I}
 (R_e')^{-4}\exp[-b'(d(x_e,y)-R_e')_+] .
$$
Then for some fixed $b'>0$,
$$
 \sum_{e\in I}(a_e^2+b_e^2)
             \le C\min(1,\mathcal A(I)).                          \tag{LZ9}
$$
For each mark apply (LZ2) to sites within half its radius with
half the radius. This bounds each density by the corresponding
weighted sum with center $x_e$ and full radius. Sum against
$K_e^2$. For sites farther away the weight $K_e^2$ itself is
bounded by the summand kernel in $\mathcal A$ times a fixed
constant. Radii below two use just the direct weight bound.
Exchange sums, use $\sum\rho=4+2h$, and also apply Q (L2) to the
whole array. For equal radius $R$ the right side is bounded by
$$
 \frac C{R^4}\sup_y \#\{e\in I:x_e\in B_R(y)\}.                    \tag{LZ10}
$$
Indeed beyond $B_R$ a ball of radius $R+l$ is covered by at most
$C(1+l/R)^4$ balls of radius $R$, summable against $e^{-b'l}$.
This allows sparse sets extending over the whole lattice.

For example, corrected fundamental chords bounded by $A/\sqrt\beta$
throughout each ball give $\mathcal K\le C A R^2/\sqrt\beta$ by
the adjoint chord bound and shell summation. One may take
$R=c_A\beta^{1/4}$ on P's logarithmic trajectory with $s\le w$
at either of its target scales. Thus **local occupancy divided by
$\beta$** controls the mass, with constants depending on $A$.
For a set of $m$ exceptional faces, the potential still permits
a direct estimate. Faces in that set with
adjoint chord at most $v$ add at most $C v\sqrt m$, by summing
$k_2$ out to distance $m^{1/4}$ and using its cap beyond.
These tests may use the full local geometry. Coldness of the six
faces incident to one marked link, as in P (P5), alone does not
supply the cold neighborhood.

The exponent four is sharp for a volume-only assertion like (LZ10).
Use the zero-flux, four-AP commuting family L/Flat with all four
detunings $1/N$ in constant-link gauge. It has $H_1,H_2>0$ and
$s\asymp N^{-2}$. Each soft vector has constant pointwise norm
by the two orthogonal charged colors and the constant modulus of
each Fourier wave. At the tie the selected two-dimensional complex
right line has site trace $2/V$, so $a_e^2\asymp1/V$ at every mark.
Taking $R=N/16$ gives matching order for every subarray in one
such ball, including a singleton. No Haar mass conclusion follows
from these reference fields.

There is also a bound for the actual hard block $G$ of Q (L1).
Write $\gamma=s_{\min}(G)>0$ on $\mathcal D$ (omit empty blocks).
For $\mathcal K(x_e,R)\le c_*$, the local right and left squared
Hilbert–Schmidt masses of the singular projections of $G$ through
height $t$ are each at most $C(t^4+R^{-4})$ after multiplication
by $K_e$. Indeed the squares of the two full restrictions are
compressions of $D^\dagger D$ on reducing spaces $\Pi,Q_+$,
and removing the paired line and the left kernel leaves reducing
singular subspaces even at ties. Apply (LZ3) with half radius
near $x_e$ and use exponential tails with the trivial local trace
bound elsewhere. In particular for O's window and actual inverse,
$$
 \begin{aligned}
 Y_{e,\tau}=\|K_e P^g_\tau\|_{\rm HS}^2
     &\le C_L(\tau^4+R^{-4}),\\
 \|G^{-1}K_e\|_{\rm HS}^2+\|K_eG^{-1}\|_{\rm HS}^2
     &\le C(1+R^{-4}\gamma^{-2}).
 \end{aligned}                                                     \tag{LZ11}
$$
Use the upper window edge $2L\tau$ and integrate
$x^{-2}=1+\int_x^1 2t^{-3}\,dt$ on each side down to $\gamma$.
The small hard height has not been discarded. Nor does a projection
bound at one mark control the sum of competitors at distant marks.

## 5. Integrated meaning

For P (P9) work on any Borel subset $E$ of $D_j$, or more generally
of its underlying low region, $j=1,2$. Restrict the marks to
$\mathcal D$, putting their scores zero elsewhere. Let $I$ be any
measurable selection satisfying §4. For the part $B_I$ of the
original score $B_{M,L'}(w)$ with indices in $I$, retaining its
actual $D_e\le M,\ Q_e\ge L'w$ tests, one has
$$
 \int_E H_j B_I\,d\mu_0
 \le \int_{E\cap\mathcal D} H_j\sum_{e\in I}a_e^2\,d\mu_0
 \le C\int_{E\cap\mathcal D}H_j\min(1,\mathcal A(I))\,d\mu_0 .
 \tag{LZ12}
$$
For instance if the bound $C\min(1,\mathcal A(I))$ on this set
is at most $\eta(1+M)/(2(L')^2)$, a proposed (P9) lower bound
with constant $\eta$ would force at least half its required
payment from the other marks. For fixed $M,L'$ an array of local
occupancy $o(\beta)$ at the stated cold radius cannot alone supply
a fixed lower fraction when the deleted mass is positive.

All complementary factors remain inside the integrals. On the
low region $H_1=s H_2$ at $h=0$. The product $H_2$ may be positive at zero
vacuum, including outside the score domain. Neither absence of a
mode concentrated on a cold sparse array nor (P8)'s unweighted
incidence controls the low deleted mass relative to $z_0$. No
typicality of the curvature test or proof of (P9) is implicit.

## 6. A positive application with the inverse between the marks

Here use [ResponseMass](ResponseMass.md) (M1) of this packet with
its hypotheses, in particular a **fixed** array $I$ of $n$ marks on
the compact inner collar, $B=0$, and its domain $\mathcal D_I$.
Assume $\mathcal K(x_e,R)\le c_*$ at the tested marks, for one
common $R$. The following calculation supplies an upper test on
the inverse costs in (M1). It retains low hard slots and is valid
even when some coincide with $s$.

Put $X=G^{-1}$, extended by zero, and $W_I^2=\sum_{e\in I}K_e^2$.
For $t=1,1/2,1/4,\ldots$ use the hard right and left projections
$P_t^R,P_t^L$ for the window $(t/2,t]$. Set
$$
 \begin{aligned}
 \Omega_e(v)&=\exp[-b_1(d(x_e,v)-R)_+],\\
 m_{e,t}&=\max(\|\Omega_e P_t^R\|,\|\Omega_e P_t^L\|),\\
 J_I&=\sum_{tR\le c_*}t^{-1}\sum_{e\in I}m_{e,t}^2 .
 \end{aligned}
$$
Here $b_1>0$ is a sufficiently small fixed constant. Only finitely
many windows are nonempty. The masses use **operator norm**, so
no rank factor is implicit in a window. We have
$$
 \boxed{\displaystyle
 \sum_{e\in I}\|K_e X K_e\|+\|W_I X W_I\|_{\rm HS}
             \le C(n+R^{-4}J_I),\qquad J_I\le 2n/\gamma .}        \tag{LZ13}
$$

Indeed in each low window the two isometries onto its hard singular
subspaces satisfy (LZ1) with mixing norm at most $t$, by applying
the same singular decomposition on the hard complements. They may
have arbitrarily many columns. With the same self-adjoint block
operator and off-diagonal mixing as for (LZ2), apply (LZ8) to
their direct sum at
sites within $R/2$ of $x_e$ with half radius. This gives
$$
 \|K_e P_t^R\|_{\rm HS}+\|K_e P_t^L\|_{\rm HS}
                     \le C R^{-2}m_{e,t}.
$$
The square root of the local complex row count is bounded by
$\sqrt{24}$, and the exponential in (LZ8) with the smaller ball
is bounded by $\Omega_e$. For more distant sites the row operator
norm is at most $\Omega_e(v)^{-1}m_{e,t}$. Summing its square
against $K_e^2$ costs at most $C R^{-4}m_{e,t}^2$ by the exponential
decay (decrease $b_1$ if necessary). Radii below two again use the
direct weight bound. In the higher windows both weighted projection
norms are at most $C(t^2+R^{-2})\le C' t^2$ by (LZ3).
On one window the inverse norm is at most $2/t$. Factoring between
the two projections gives
$$
 \|K_f X K_e\|_{\rm HS}\le C+
 C R^{-4}\sum_{tR\le c_*}t^{-1}m_{f,t}m_{e,t},
$$
since the high windows sum as $\sum t^3$. Sum the diagonal, then
use $\|W_I X W_I\|_{\rm HS}^2=\sum_{f,e}\|K_f X K_e\|_{\rm HS}^2$
and the triangle inequality in the array of these norms. Each
rank-one array $(m_{f,t}m_{e,t})_{f,e}$ has Euclidean norm
$\sum_e m_{e,t}^2$. This proves (LZ13). The last bound sums
$t^{-1}$ down to $\gamma$ with $m_{e,t}\le1$.

Consequently let $E\subset\mathcal D_I$ have the stated curvature
control and satisfy
$$
 \sum_{e\in I}d_e\ge c>0,\qquad
 w\big(1+n(1+\sqrt\beta)+R^{-4}J_I\big)\le C_0,
$$
where $d_e$ is the actual first response of Q (L2).
Using (M1) gives, without division,
$$
             w^j\int_E H_j\,d\mu_0\le C_{c,C_0} z_0,\qquad j=1,2.
 \tag{LZ14}
$$
For example at $R=c_A\beta^{1/4}$ and $n=O(\beta)$ on P's fitted
scales, $\gamma\gtrsim w$ suffices for the inverse condition. The
more local test $wJ_I=O(R^4)$ can tolerate lower hard heights when
their two singular spaces are sufficiently remote. The response
lower bound remains an input, for instance from P/Coercivity
(C2) or (C6). This application cannot be maximized over unrelated
arrays inside the integral. In contrast (LZ9)–(LZ13) as pointwise
bounds allow simultaneous adaptive choices.

## 7. Exact replay

Run `python3 -I -B localize_checks.py` with SymPy. It checks
17,496 digital frame root and edge cases in a four-dimensional cube,
including 25,272 plaquette swaps with noncommuting rational unit
quaternions. It checks the scalar kernel convolution and square tails
on the periodic sides 4, 6, 8 and six algebraic principal-plane
fixtures including ties, zero and the two tall orientations. Each
fixture checks the block equation on both the selected spaces and
hard subspaces, with a failure test for the unswapped operator on
positive minima. The last test verifies the weighted trace identity and the array-norm
step of (LZ13) for 729 rational window configurations.
The fixtures test the proof mechanisms. The uniform constants
and integral comparisons use the arguments above.

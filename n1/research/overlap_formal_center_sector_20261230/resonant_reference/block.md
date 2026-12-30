# A two-dimensional block and four separated variations

Use the [conventions and inputs](README.md). This part is independent
of the regular interaction estimates. It applies to the bare band
and to **every** accumulated width in A/occupied_bands, on a weak
neighborhood of the resonant flat field. The stationary rows, when
present, need the specific uniform path bounds in §2. Write $n$ for
the side at the chosen resolution, $V=n^4$ and $\Gamma$ for chirality.

## 1. Actual variations of links

Use the cut realization of Flat/deformation §1. Choose the smaller
nonempty part of the partition of the four axes, with incidence
vector $v$, $m=v\cdot v\in\{1,2\}$, breaking ties deterministically.
Take $I=-i\sigma_1$ on its outgoing wraps and $J_c=-i\sigma_2$
on the complementary wraps. The periods are
$b_{\mu\nu}=v_\mu+v_\nu$ modulo two. The three fermion characters
are $v,\mathbf 1-v,0$ respectively. These already include the four
AP seams. In particular the third color has a single constant site
wave with both Weyl pairs. Choose distinct axes $a',b'$ in the
complement. Put $K=\operatorname{ad}(J_c/2)$, so
$Ke_3=e_1,\ Ke_1=-e_3$. Here $e_i$ is the real adjoint color basis.

Take $n$ a multiple of 32 as in the actual recursion. Let
$u=v\cdot x$ in integer lattice units. On $0\le u<n$ take four
tents $f_j(u)=(1-|u-c_j|/r)_+$ with
$c_j=(2j-1)n/8,\ r=n/32$ and $1\le j\le4$. Extend by
$f_j(u+n)=-f_j(u)$. Each mean over the indicated representatives
is $\mu=r/n=1/32$. These profiles are $32/n$-Lipschitz on the
integer line. Their nonzero slabs have mutual distance $\ge c n$
in the periodic maximum metric, since a step of max length $l$
moves $u$ by at most $ml$. Let
$$
 F=t_1 f_1+t_2 f_2,\qquad G=t_3 f_3+t_4 f_4,\qquad
 U_\mu(x)=\exp[(J_c/2)(1_{\mu=a'}F(u)+1_{\mu=b'}G(u))] .             \tag{1}
$$
Here $U$ denotes cover links. A translated value of $u$ must keep
its sign on continuation, even on the chosen fundamental box.
Conjugation by $I$ negates $J_c$, while conjugation by $J_c$
fixes it. Thus (1) has the required gauge transitions. The
periodic link on a wrap is the cover link times its transition on
the right. Parallel transverse links commute. The largest corrected
face chord is $O(t/n)$, $t=\max|t_j|$, by the finite differences of
the tents. The corrected signs also hold on the double wraps.
The construction changes neither the bare coupling nor the spin.

## 2. The band and the curvature displacement

Write $P=P_M(U)$ for the actual self-adjoint occupied projection,
$P^0=P_M(1)$ on the flat cover, $M=L^{J-s}$. Use the bands (1)–(5)
with either of their indicated width multipliers $\theta_M$ and put
$\rho=1/(2M\theta_M)\in[1/4,1/2]$. The smooth reference uses
$\theta_M=1/M$. On signed meshes the occupied graph over plus is
$$
 X(p)=-i(\gamma\cdot v_M(p))_{-+},\qquad
 X(p)=-\frac{i(\gamma\cdot p)_{-+}}{\rho |p|^2}+O(1)
                 \quad(p\ne0).                                    \tag{2}
$$
Indeed the principal alias in bands (2) gives
$2M\theta_M p/|p|^2+O(|p|)$ by the Taylor expansion of the Wilson
functions and the centered geometric sum. Nonprincipal aliases are
bounded uniformly by the summable estimate in bands §2. Away from
zero use the real graph bound. At $p=0$ use $P^0(0)=P_-$ and
$\partial_\mu P_M(0)=i\rho\Gamma\gamma_\mu$, **without** using
the graph. For $M=1$ the operator is the positive Wilson projection
and its free square root uses the positive real branch. In particular
these slopes are for the half-overlap.

At the resolution used below the dressed ket is
$\bigwedge(1+C)\Psi_P$, $C=(1-P)G_sP$. Its scalar
$e^{-I_s}$ is kept separately. At the bare end $C=0$. Otherwise
use A/occupied_stationary 61–97,149–165, Winding/charts §1.
In $G_s$ split off all rows with a full-period curvature read,
or length $\ge c_0 n$ for a fixed small $c_0>0$, retaining the
other rows as $G_s^\circ$. Truncate complete color tensors and
their spin-reality orbits (stationary 103–116,137–145). Equivalently
average the truncated rows with their spin-reality conjugates.
This preserves the error bound because the original graph has
this reality. Use the prescribed history, including
its original signs, before this split. Both endpoint sums of the
omitted terms are $O_L(e^{-c_L n})$, absorbing polynomial length
factors. The curvature coordinates are bounded on the full compact
group in this use. No small-holonomy assumption is made. We use
$C^\circ=(1-P)G_s^\circ P$ in the leading calculation and restore
the difference by an absolute estimate in [difference §1](difference.md).
This is an error decomposition, never a new transition rule.

In a sufficiently small cover-link ball, $P$, $C^\circ$ and
their fixed-order real variations through four are bounded in
both matrix sums uniformly in $M,n$, with constants depending at
most on $L$. For $P$ with $M>1$, each differentiated transported
Fourier term costs a fixed path moment, finite by bands §2.
The sign projection on the near-involution uses a contour about
$+1$ and the uniformly summable flat resolvent (the involution
has just the two signs). Neumann expansion in the cover-link
radius pays these same variations. For $M=1$ the gapped free
Wilson resolvent on the sign contour has a uniform thin momentum
strip by the Wilson gap and bounded trigonometric coefficients.
Its Fourier rows have exponential decay. Use the same resolvent
argument. For $G_s^\circ$ differentiate the transported Lie
coordinates and paths in the exponential bound of stationary §3.
In particular $C^\circ(1)=0$ and along (1)
$$
                   \| (C^\circ)_1\|\le C_L t/n .                    \tag{3}
$$
Here subscripts 1 and 2 denote homogeneous Taylor parts, including
the parameters. Every nonzero first derivative in a retained
curvature row uses the plaquette circulation, bounded by $C t/n$.
The estimates in this paragraph apply to a fixed number of
unit-supremum link variations. For the omitted part only the
value estimate is needed.

Simultaneous conjugation by $I$ changes $t_j$ to $-t_j$ for all
$j$. On paths in the adjoint representation this is compatible
with both transitions, and local curvature rows transform
covariantly. Indeed the rotated transition can differ only by a
central sign. Winding **fundamental** curvatures were separated
above. Thus the color-$3$ to color-$3$ first variation of both
$P$ and $C^\circ$ vanishes. This exact first-order zero is important
even if a bound of order $t/n$ is available.

## 3. The reduced determinant

Let $Z_\pm$ be the two constant $e_3$ spin spaces of the two
chiralities (complex dimension two each), and $R$ the rest of plus.
Set $\mathcal F=Z_-\oplus R$. Define $X$ by (2) on $R$, extended
by zero elsewhere. Its image lies in minus perpendicular to $Z_-$.
The map $Y=(1+X)|_{\mathcal F}$ has image $\operatorname{ran}P^0$.
Use paired orthonormal bases ordered as
$(e,\mathfrak j e)$ with $\mathfrak j e=-J_{\rm spin}\bar e$,
as in A/occupied_words 34–53,
ordering the zero pair first on both sides. Changing the order
of whole pairs costs no sign. In counting-measure norm, put
$$
 A_*=\det_{\mathcal F}(Y^*Y)^{-1/2},\qquad
 \Psi_{P^0}=A_*\,\bigwedge(1+X)\Omega_{\mathcal F}.
$$
Here the scalar is the inverse square root of the complex
determinant. Every nonzero momentum has length at least $\pi/n$,
so $A_*\ge(c/n)^{6V-2}$ and $\|X\|\le Cn$. Both site row and
column $\ell^2$ norms of $X$ are bounded by an absolute constant,
by $V^{-1}\sum_{p\ne0}|p|^{-2}\le C$ on each mesh, summing
dyadic shells. This estimate includes the punctured periodic
mesh. $A_*$ is strictly positive even when the physical free
vacuum vanishes.

Define the square matrix and positive frame normalization
$$
 B=P_+(1+C^\circ)P Y:\mathcal F\longrightarrow Z_+\oplus R,\qquad
 j=\det_{\operatorname{ran}P^0}(P^0 P P^0)^{-1/2}.
$$
The paired wedge of $P$ on the flat occupied orthonormal basis
has norm $j^{-1}$ and positive paired orientation after orthonormalization.
Consequently
$$
 A_*^{-1}\langle\Omega_+,\bigwedge(1+C^\circ)\Psi_P\rangle
  =j\,\det B_{RR}\det_{\mathbb C} E,\qquad
 E=B_{00}-B_{0R}B_{RR}^{-1}B_{R0}.                                 \tag{4}
$$
At zero the regular block is the identity and all other blocks
vanish. This is the complex determinant of **one occupied map**
in the paired-wedge formula A/occupied_words. Its zero block is
one quaternion, so a quaternion of length $l$ contributes $l^2$.
There is no squaring of the Majorana functional. We have inverted
only the regular block and the positive frame Gram matrix.
For $nt$ small the changes in the regular columns have norm
$O_L(nt)$ and in the zero columns $O_L(t)$. Thus for $Vnt=o(1)$,
$j\det B_{RR}=1+O_L(Vnt)$ by the determinant product bound.
Block expansion gives
$$
 E=(B_2)_{00}-(B_1)_{0R}(B_1)_{R0}+O_L(n^2 t^3),
 \qquad \|(B_2)_{00}\|\le C_L t^2 .                                \tag{5}
$$

## 4. The singular term is a one-dimensional AP inverse

The following calculation avoids a continuum replacement. For a
constant color-$3$ spinor, the linearized $P$ acts to leading
order by
$$
       P_1=\rho\Gamma(\gamma_{a'} F+\gamma_{b'}G)K+O_L(t/n) .       \tag{6}
$$
This formula applies on those columns and their adjoint rows in
Hilbert norm. No estimate of this form is needed at arbitrary momenta. To prove
it, lift the flat convolution. Freeze the gauge variation on each
path at its output site. The Lipschitz error costs $Ct/n$ times
a second path moment. In a differentiated contour formula the
same replacement can be made along the resolvent paths using
their exponential sums. The continued signs of the profile
are essential. A frozen constant generator commutes with all
its translates. In the lifted symbol it replaces $p_\mu$ by
$p_\mu-iK F_\mu$, by the convention that the forward hop reads
$x+\hat\mu$. Functional calculus respects that translation, so
the derivative is $-i\sum_\mu\partial_\mu P_M(0)K F_\mu$.
The argument uses the full-space lifted rows **before** the
freezing, and imposes no constant twisted link perturbation on
the torus. Division by $\sqrt V$ in a normalized constant wave
cancels the output counting volume. Self-adjointness gives the
corresponding row assertion. Formula (3) costs the same error.

Let $A=\gamma_{a'}$, $B'=\gamma_{b'}$ and $T=\gamma\cdot v$.
The $R0$ first-order column is therefore $\rho(AF+B'G)_{+-}$
in color 1 on a constant input, up to $O_L(t/n)$. The $0R$
row on the minus part of $Y$ is its signed return with
$Ke_1=-e_3$, followed by taking the site mean. The direct plus
part of $Y$ costs only $O_L(t)$ there. All errors in their
product cost $O_L(t^2)$ since $\|X\|\le Cn$.

On color-1 waves depending on $u$ with antiperiodic continuation,
write $\partial h(u)=h(u+1)-h(u)$, so
$$
  (\partial^{-1}f)(u)=\sum_{l<u}f(l)-\tfrac12\sum_{l=0}^{n-1}f(l)
                  \quad(0\le u<n).                               \tag{7}
$$
The restricted symbol in (2) at $p=qv$, $q=(2l+1)\pi/n$
represented in $[-\pi,\pi)$, gives
$$
       X=\frac{T_{-+}}{\rho m}\partial^{-1}+O(1)
$$
in operator norm on this space. Indeed
$(e^{iq}-1)^{-1}=1/(iq)+O(1)$ uniformly on that interval.
The map from one-dimensional waves to site waves is isometric
for the respective mean norms, since the phase modulo $n$ is
uniform and the two factors in an inner product acquire the same
sheet sign. In particular there are no unresolved high harmonics.

Substituting into (5), the mixed part is
$$
 \frac{\rho}{m}(A T B')_{+-}
       \left[\overline{F\,\partial^{-1}G}
                    -\overline{G\,\partial^{-1}F}\right],
$$
where the bar denotes the mean. We used $B'T A=-A T B'$.
The two diagonal terms are $O(t^2)$ because
$\overline{F\partial^{-1}F}=-\overline{F^2}/2$, and similarly
for $G$. All nonzero sites of $f_1,f_2$ precede those of
$f_3,f_4$, with disjoint supports. Thus (7) gives exactly
$$
 E=-\frac{\rho n\mu^2}{m}(A T B')_{+-}
          (t_1+t_2)(t_3+t_4)+O_L(t^2+n^2 t^3).                     \tag{8}
$$
The spin block is a quaternionic map with both singular values
$\sqrt m$ by Clifford anticommutation and the spin reality.
Its determinant in paired frames is $m$. The proof works for
both sizes of the cut. In particular, all constants are uniform
in the accumulated width.

Take the alternating difference $\Delta_4$ on $t_j\in\{0,\delta\}$
with signs $(-1)^{4-\#\mathrm{on}}$. For $n\to\infty$ and
$n^5\delta\to0$, (4)–(8) give
$$
 \Delta_4\left[j\det B_{RR}\det E\right]
   =\frac{4\rho^2\mu^4}{m}\, n^2\delta^4
      +O_L\left(n^2\delta^4(n^{-1}+n^5\delta)\right).               \tag{9}
$$
Indeed the second difference of each squared sum of two switches
is $2\delta^2$. A perturbation of a two-by-two determinant costs
at most a constant times its norm times the error plus the
squared error. No lower bound on any individual vertex is needed.
The positive leading coefficient is at least $\mu^4/8$.

## 5. The all-on vertex defeats the direct inverse estimate

Here is a quantitative obstruction to reusing A/division_small
(3)–(4) at a single nonflat field. Set all four parameters equal
to $\delta$ at the resolution (10), without jitter. Retain even
the long stationary rows, writing
$$
     Z=(1+C)P Y,\qquad \widetilde B=P_+ Z
$$
and use tildes for its regular pivot and Schur block. Take
$x\to\infty$ in (10) at fixed $L,h_*$, uniformly for
$J\ge s_*+1$ with the same path bounds. Separately, the bare
calculation at this side takes $M=1$, $J=s_*$ and $C=0$. These estimates
concern the dressed reference plane **before** the log $R_s$.

Restoring omitted rows changes $B$ by $O_L(n e^{-c_L n})$ in
operator norm. The regular inverse remains bounded by two.
The Schur block changes by $O_L(n e^{-c_L n})$ by subtraction
and the inverse difference formula, since the off-diagonal blocks
are bounded. By (8) both singular values of $\widetilde E$ are
$$
         (4\rho\mu^2/\sqrt m+o(1))\, n\delta^2 .
$$
In this limit $n\delta\to0$ and $e^{-c_L n}=o(\delta^2)$.
In particular the physical plus projection on this reference
plane is invertible. Write its inverse into the full one-particle
space as $T=Z\widetilde B^{-1}$. Block elimination gives on
$Z_+\oplus R$
$$
 T(u,v)=Z(z,-\widetilde B_{RR}^{-1}\widetilde B_{R0}z)
                +Z(0,\widetilde B_{RR}^{-1}v),\qquad
 z=\widetilde E^{-1}(u-\widetilde B_{0R}\widetilde B_{RR}^{-1}v).
$$
Here $\|\widetilde B_{0R}\|=O_L(n\delta)$ and
$\|\widetilde B_{R0}\|=O_L(\delta)$. On the regular columns
$\|Z\|\le C_L n$, while on $Z_-$ its difference from the
inclusion is $O_L(\delta)$. Thus the first term differs from
the inclusion of $z$ by $O_L(n\delta)\|z\|$. The second has norm
$O_L(n)\|v\|$, negligible compared with $(n\delta^2)^{-1}\|v\|$.
Taking $v=0$ gives a matching lower bound, so
$$
   \|T\|=(\sqrt m/(4\rho\mu^2)+o(1))/(n\delta^2).
$$
The same asymptotic holds for the minus graph $P_- T$, since
$P_+T$ is identity. A normalized constant plus spinor in color 3
has $\sqrt V=n^2$ as its sum of absolute site coefficients in
the corresponding fixed unit spin direction. At least one
unit-site column of the minus graph must therefore have norm
$\ge c_L/(n^3\delta^2)$, diverging with the delay in (10).

In fact even the conjugated projected creation columns in
A/occupied_rotation §4 have this problem. Extend the minus graph
by zero to $G=P_-T P_+$, distinct from the stationary row $G_s$.
For any fixed normalized constant $u\in Z_+$, $P^0u=0$, so
$\|Pu\|=O_L(\delta)$, while the preceding formula for $T(u,0)$
gives $\|Gu\|=(1+o(1))\|G\|$. Hence
$$
 \|(1-G)(1-P)u\|\ge \|Gu\|-\|G\|\,\|Pu\|-1
                 \ge (1-o(1))\|G\|.
$$
By the same $n^2$ coefficient sum, in each fixed plus spin
direction at least one site (possibly varying with the parameters)
has a projected creation column of norm $\ge c_L/(n^3\delta^2)$
after this direct conjugation. See difference §1 for the
conjugation rule.

Likewise the compression of $G$ from $Z_+$ to $Z_-$ is
$(1+E_{\rm err})\widetilde E^{-1}$, with
$\|E_{\rm err}\|=O_L(n\delta)$ by the same $v=0$ formula.
Its two singular values are asymptotic to $\|G\|$.
Thus for a unit $w\in Z_-$, $\|G^\dagger w\|\sim\|G\|$
and $\|(1-P)w\|=O_L(\delta)$. The reverse triangle inequality
gives $\|(1+G^\dagger)P w\|\ge (1-o(1))\|G\|$. This proves
the corresponding site obstruction for projected removals.

This rules out the direct uniform column bound
on this sequence, even with the original projection on the
slots. It does not imply divergence of any prescribed physical
observable or a lower bound after gauge integration.
The tilted graph in (12) avoids this inverse altogether.

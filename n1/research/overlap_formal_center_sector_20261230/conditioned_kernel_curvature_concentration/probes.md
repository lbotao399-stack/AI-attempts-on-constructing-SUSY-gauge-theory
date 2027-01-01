# Response to the protected kernel across an entire ball

Use SD = conditioned_exterior_signed_difference at
`09ccd76a858ba8696a23f844847ec09f1d4e8987`, especially README and
root (R1)–(R4), and CF = conditioned_first_defect at
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`,
response (R1)–(R7) and moments (M2). Use the same physical
side, height $t$, gauge weight, all four AP seams and fixed
protected event $\mathcal A$ including removals. $E_m$ uses
the actual matched law at the first node. No translation of
that law is used. Write $\mathcal A^*$ for the signed index
event without removals. We distinguish two estimates.

* On $\mathcal A$ itself the result uses link weights determined
  by the gauge density and the restrictions. It is uniform over
  simultaneous admissible choices, even field-dependent ones.
* A version on $\mathcal A$ with **unit** weights on all links
  having specified plaquette slack uses an explicit comparison of
  the two sector integrals. It does not require a single variation
  to stay inside the removals.

At a marked origin, the response is a matrix with **all** exact
majority zero modes as outputs and **all** opposite soft modes as
inputs. We stack the derivatives from the links throughout the
ball. For even flux parity at most two quaternionic input directions
can have appreciable aggregate response, up to a vanishing expected
error. For odd parity we need no exceptions. This controls part
of the actual local trace even on the large-curvature region of
SD (R3). We do not prove that a large joint local trace must
produce a large derivative.

## Matrices and admissible tests

Use the protected field $Y$ and the original massless half-overlap
$D$. Write $M$ for the opposite chirality, $F=D|_M$,
$S=\mathbf1_{[0,t^2]}(F^*F)$, and $P_0^+$ for the projection
onto the majority kernel from SD (R2). On $M$ count singular
values and eigenvalues in quaternion dimensions, i.e. once
per Kramers pair. $D$ is normal, so $P_0^+$ is orthogonal to
the range of $F$, in particular subordinate to CF's output
projection $R$. Differentiating along a right Lie direction
at a positive link $e$, put
$$
 B_e(v)=P_0^+(\partial_{e,v}F) S .
$$
Freeze both projections. This is quaternion-linear in the
input and real-linear in $v$. For an orthonormal Lie basis $v_i$
the operator norms $\|B_e(v_i)\|$ are bounded by a fixed $C$,
by CF (M2) or its contour proof. No derivative of a spectral
cut at a crossing is taken.

For every center $z$ take $\mathcal L_z$ to consist of all links
with tail in $B_{\lfloor\beta\rfloor}(z)$. One can enlarge the
radius to any fixed power of $1+\log N$. Use all the following
masks $J$ within $\mathcal L_z$, with $p$ the real response rank
and $l$ the quaternionic singular count in CF (R2).
$$
 \begin{array}{c|c|cc}
 h & |J|&p&l\\\hline
 0&1,2,3&3&1\\
 0&1&1&2\\
 1&1&1&1
 \end{array}                                                     \tag{P1}
$$
Set $b=p+2l$, so $b=5,3$ respectively for $h=0,1$.

For each entry take $\kappa_{J,l}$ exactly as in CF/response
(R3), in the actual event, using its maximum over covering
half cubes and degree $\lceil(1+\log N)^3\rceil$. The same
definition is used for three links as justified below.
Allow any measurable weights $0\le a_{z,e}\le1$ satisfying
$$
       \min_{e\in J}a_{z,e}\le \kappa_{J,l}
           \quad\text{for every listed mask}.                     \tag{P2}
$$
Thus one badly conditioned triple need not penalize all other
links. Taking at each link the minimum of the incident certificates
always works. These minima are strictly positive almost surely
at each finite cutoff. In a chart at a positive point, almost
surely the restricted gauge density has positive integral in
the cube by disintegration. The weighted polynomial integral
in CF (R3) is then a norm since a nonzero polynomial cannot
vanish on a set of positive volume. The derivative seminorm
is bounded in that norm in finite dimension. This is no
uniform lower bound. CF uses fixed charts. Frame-dependent
certificates may be used in fixed coordinates or transported
with the frames, or the resulting estimates averaged over
frame choices.

Form the positive operator on $S$
$$
 G_z=\sum_{e\in\mathcal L_z}\sum_{i=1}^3
                 a_{z,e}^2 B_e(v_i)^* B_e(v_i).
$$
Let $k=2$ for $h=0$ and $k=0$ for $h=1$. In decreasing order
padded with zeros we obtain
$$
 E_m\max_z \lambda_{k+1}(G_z)
 \le
 \begin{cases}
 N^{-1/3+o(1)} & h=0,\\
 N^{-1/4+o(1)} & h=1 .
 \end{cases}                                                      \tag{P3}
$$
This even bounds the expectation with the supremum over (P2)
inside. There are finitely many masks at fixed cutoff, and the
allowed weights form a finite union of closed boxes with coordinate
endpoints among the certificates, zero and one. Monotonicity
allows use of their upper corners.

## Few-link estimate and a common right space

Write $\mathcal E_J(p,l,u)$ for CF's event using its **larger**
output $R$. A witness for our compressed matrices is a witness
there, by min–max and norm contraction. For each (P1) entry
and $N^{-1/2}\le u\le C$ the native law satisfies
$$
 E_{P_{\mathcal A}}
     [\kappa_{J,l}\mathbf1_{\mathcal E_J(p,l,u)}]
          \le (1+\log N)^{O(1)}(t/u)^b .                           \tag{P4}
$$
For three links this extends CF's proof only in fixed dimension.
Specifically use product charts in $d=9$, shrinking all three
radii by a common fixed factor so the same gapped complex sign
series converges through polyradius four. Each changed stencil
has range supported on at most six endpoints, so the degree-$j$
difference has rank $O(j)$ and the weighted exterior minors obey
CF (R4) with a changed constant in $e^{C(1+\log N)^2}$.
Their degree-$n$ real Taylor approximants with $n=\lceil
(1+\log N)^3\rceil$ have error $e^{-c n}w$ including derivatives
through four as there. The hard minor bordered by a single
quaternion line gives CF (R5) with the same two determinant
powers. On each dyadic bin the single-complex-entry border
derivatives of (R6) norm the response. A maximal determinant
basis on the bin now has $m'=\binom{n+9}{9}$ members. Its
gradient matrix has third singular value at least $cu/(m't)$
on the responding subset as in CF §4. Each absolute three-minor
integrates to at most $C n^3$ there by freezing the other six
coordinates and using the same polynomial area formula. There
are $\binom93\binom{m'}3$ such minors. Hence the responding
volume is at most $(1+\log N)^{O(1)}(t/u)^3$. Sum over the
$O((1+\log N)^2)$ bins, combine with the two determinant
powers and integrate over exteriors. This proves (P4) also in
this case. The gauge indicator remains in the certificate. No
conditional independence in the tilted law is used.

Here is the rank argument. At any fixed $z$ let $T_j$ denote
the matrices $a_{z,e}B_e(v_i)$, one per real axis. Call a
mask bad if its event in (P4) holds at $u$ **and** its
certificate is at least $u/C$, increasing $C$ if necessary.
Suppose no listed mask is bad. In odd parity each $T_j$ then
has norm at most $u$. In even parity each $T_j$ has second
quaternionic singular value at most $u$. Moreover no three
distinct columns $T_j$ can satisfy
$$
       \Big\|\sum_{j\ \rm chosen} c_j T_j\Big\|_{\rm op}
                 >u |c|_2\qquad(c\in\mathbb R^3\setminus\{0\}).
                                                                    \tag{P5}
$$
Indeed any witness requires every participating weight to
exceed $u/C$ by testing coordinate axes. Removing the weights
does not decrease the minimum expansion since rescaling the
coordinates by their reciprocals increases length. The three
axes, even if some are on the same link, span a real three-plane
in the listed mask. Condition (P2) then gives a bad mask.
The singleton assertions use the same argument.

In even parity we claim there is a **single** subspace of
quaternionic codimension at most two in $S$ on which every
$T_j$ has norm $\le C'u$. Test the operators by
$\ell(T)=\Re\langle y,T x\rangle$ on unit complex vectors,
a compact norming family. Choose two tests and two columns with
maximal absolute $2\times2$ determinant $d$. If $d>0$, call
those columns $T_1,T_2$. Match the two tested values of each
other column by $c_1 T_1+c_2 T_2$. Both real coefficients are
at most one in absolute value by Cramer's rule. Test the residual
by any third test. Its value times $d$ in absolute value equals
the absolute determinant of the resulting three by three matrix
$H$. By failure of (P5) a unit real vector $v$ has
$|Hv|_2\le\sqrt3 u$. Every cofactor is bounded by $d$, so
$|\det H|=|\operatorname{adj}(H)Hv|_2\le3\sqrt3 d u$.
The residual operator norm is therefore at most $3\sqrt3 u$.
If $d=0$ a single maximal tested entry gives exact real multiples
with coefficients bounded by one, or all columns vanish. Drop
the first right quaternionic singular line of each chosen
column when present. The second-singular-value bounds prove
the claim. This step uses neither a gap in $F$ nor a common
spectral basis for the different derivatives.

In either parity, min–max now bounds $\lambda_{k+1}(G_z)$ by
$C |\mathcal L_z| u^2$. There are at most
$V(1+\log N)^{O(1)}$ masks over all centers. At $m=m_*$ the
design-averaged density relative to independent top fields
is bounded by two except on a set of matched probability
$e^{-cN}$, by SD (R4)'s proof. Thus (P4) and the bad mask
threshold give
$$
 \Pr_m\{\max_z \lambda_{k+1}(G_z)> C |\mathcal L_0|u^2\}
 \le (1+\log N)^{O(1)} V t^b u^{-b-1}+ e^{-cN}.                     \tag{P6}
$$
Take $d_*=br/2-4$, equal to $1$ or $1/2$. Integrate the tail
against $2u\,du$, using one below
$u=N^{-d_* /(b+1)}$ and the deterministic bound
$\|G_z\|\le C |\mathcal L_0|$ to stop at a fixed constant
in $u$. Since $Vt^b=N^{-d_*+o(1)}$, this proves (P3).

## Unit weights at fixed removals by an integral comparison

Use [transfer](transfer.md) (T7) for the specified PI removals.
For other restrictions the following variant requires that extra input. Let $Q_T(t)$ be the
top divided integral on $T$ in SD, before normalization. Suppose
$$
 \frac{Q_{\mathcal A^*}(t)}{Q_{\mathcal A}(t)}
   \le 1+N^{-r-51/100+o(1)}/\Omega,
 \qquad \Omega=t^2 Q_{\mathcal A}(t)/Q_{\mathcal I}(t)>0.           \tag{P7}
$$
Only this variant uses that comparison. Fix $B>0$. Give unit
weight to **every** link whose incident corrected faces have
angular distance at least $\beta^{-B}$ from the true outer
edge of the positive convolution support. Give zero to the
others. Then (P3) still holds whenever $\Omega\ge N^{-r-51/100}$ or $Q_{\mathcal A}(t)/Q_{\mathcal I}(t)\ge N^{-51/100}$.
More generally the probability bound in (P6) holds with its
first term replaced by
$$
 (1+\log N)^{O_B(1)} V t^b u^{-b}
                         Q_{\mathcal A^*}(t)/Q_{\mathcal A}(t).
                                                                    \tag{P8}
$$
For no removals the ratio is one, with no hypothesis on $\Omega$.

To verify the geometry use the original convolution of A/gauge_weight
§1. On the unit three-sphere write $\gamma=2\arcsin(1/480)$
for the angular support radius of its bump $f$. The convolution
$w$ is positive precisely at angles $s<2\gamma$ by the triangle
inequality and the geodesic midpoint. With $\delta=2\gamma-s$
one has $w\ge c\delta^3 e^{-C/\delta}$, by integrating on the
midpoint ball of radius $\delta/4$. Indeed the positive bump
denominator $b(X)=1-240^2(2-\operatorname{Tr}X)$ is comparable
to the distance to its wall inside the ball of positivity,
by its nonzero radial derivative there at the wall. Also
$|\nabla\log w|\le C\delta^{-2}$. To check, differentiate the
second bump and bound its derivative by $C b^{-2}e^{-1/b}$
where positive, zero elsewhere. On $b\ge c_1\delta$ this costs
at most $C_{c_1}\delta^{-2}$ times the bump. On the rest it
costs $C e^{-1/(2c_1\delta)}$, absorbed by the lower bound
on $w$ for small enough fixed $c_1$. These bounds are insensitive
to central corrections.

For any listed mask of unit links, all variations in a chart
cube of radius $c\beta^{-1-2B}$ about the point keep at least
half the initial angular slack on the affected faces. The log
gauge density changes by a bounded amount, using the Wilson
derivative $O(\beta)$, the preceding estimate and the bounded
number of affected faces. The index is unchanged on this
neighborhood by the Wilson gap. Thus for $\mathcal A^*$ the
certificate is at least $(1+\log N)^{-C_B}$ by the elementary
interior Markov polynomial bound of CF §1 in dimension at most
nine. This checks only the **unremoved** event. First apply
(P4) on that event with its own certificates. Restrict back
to $\mathcal A$ by positivity, paying exactly the displayed
ratio, then pass to the matched law as in (P6). This proves
(P8) without (P7). Under (P7) and the lower bound on $\Omega$
or the stated bound on the divided integral ratio (using
$t^2=N^{-r+o(1)}$) the ratio costs $N^{o(1)}$. Tail integration gives
exponents $2d_*/b$ of decay, larger than those in (P3)
for both parities. No mass comparison is inferred for smaller
$\Omega$ and no global collar slack is assumed.

## A positive part of the actual marked score

For a.e. $x\in[0,1]$ put
$S_x=\mathbf1_{[0,t^2(1-x))}(F^*F)\le S$.
For any measurable spatial subregion of the ball, depending
on $Y,z$, let $C_z$ project onto its sites on $M$. In particular
take the whole ball or just the part omitted by SD (R3). Then
$\frac12\operatorname{Tr} C_z S_x$ is precisely the corresponding
sum of $u'_Y(w,x)$ there. Set
$$
 H_{zx}=S_x G_z S_x,\qquad
 J_{zx}=\min(S_x,N^{1/5}H_{zx})
$$
by functional calculus on the soft space and zero elsewhere.
This mark responds to the exact majority kernel, at the
aggregate singular scale $N^{-1/10}$. Form the AC function
$A_{\rm act}$ vanishing at zero with derivative
$$
 A_{\rm act}'(x)
    =\tfrac12\sum_z \tau_Y(z)\operatorname{Tr}(C_z J_{zx}),
 \qquad
 \tau_Y(z)=\operatorname{tr}P_0^+(z,z)/\operatorname{Tr} P_0^+ .
$$
Both this derivative and the one obtained with $S_x-J_{zx}$
are nonnegative. Together they give the original integrand
derivative, including any extra zeros. We obtain
$$
 E_m\|A_{\rm act}\|_{\rm AC}\le
 \begin{cases}
   2+N^{-2/15+o(1)}& h=0,\\
   N^{-1/20+o(1)}& h=1 .
 \end{cases}                                                       \tag{P9}
$$
Indeed the first $k$ quaternion lines cost at most $k$ even
after selecting a region. Compression cannot increase the
next eigenvalue. The remainder costs at most
$C\beta^4 N^{1/5}\max_z\lambda_{k+1}(G_z)$ by the spatial
rank and $\sum_z\tau_Y(z)=1$. Apply (P3). This argument works
at every $x$, including after compression to a particular
degenerate soft spectrum. No mark is applied to the probability
law. The entire cross term on these spatial sets still costs
$o(\beta^{-1/100000})$ by SD (R4).

There is a concrete necessary condition for a large missed
integrand. At fixed $z,x$ the remaining trace lives on the
subspace in $S_x$ where $H_{zx}<N^{-1/5}$. Every unit vector
$v$ there satisfies
$$
 \sum_{e,i}a_{z,e}^2\|P_0^+(\partial_{e,v_i}F)v\|^2<N^{-1/5}.
$$
In particular the bound holds for every real combination of
these weighted derivatives with coefficient vector of unit
length, after squaring the norm. A remaining half-trace
greater than $j$ requires more than $j$ quaternion dimensions
of that subspace with nonzero spatial restriction, since the
compressed score is a contraction. This describes an entire
weakly responding subspace, even if the physical singular
vectors are not a basis of it. Neither a lower bound on these
derivatives from co-location alone nor a probability estimate
excluding this subspace is shown. The actual marked mean,
the full first reading and the physical row estimate stay open.

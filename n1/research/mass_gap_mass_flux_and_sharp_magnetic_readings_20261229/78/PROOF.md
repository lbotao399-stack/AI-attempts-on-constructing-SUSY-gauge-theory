# Two charged readings determine the leading finite magnetic gap

## Statement and conventions

Fix the original periodic auxiliary magnetic reference of MagneticGrid. Use
its counting Hilbert space of site, colour and physical spin entries. Write
$P$ for the plus projector and $Q=1-P$ for minus. In this note $P,Q,A,W,F,L,Z$
denote orthogonal projectors and, where appropriate, their ranges. The
letters $P$ and $A$ in the formulas are subspaces of **one** periodic box.
They do not label two different spin structures.

Take the actual unmodified arguments of
[original_tests](../XuGap/Sprint78BandBounds.lean#L28). Thus $s$ is a
`Selection`, $n\ge1$, `ready s B n K` holds, $U$ lies in the open
$n^{-4}$ product patch about `reference s.ε n`, and $d$ is a `Band U B`.
Use the final $F$ acting by `onFields d.F`. The unshifted word enters the
trial bounds and the shifted word enters the response. Neither word takes
the place of $F$. In half-overlap units,
$$
 D_F=(2P-1)(F-Q)=PF+Q(1-F),\qquad Z=F^\perp\cap P .
$$
This is the literal `bandDirac d.F` by `band_graph`, `band_action` and
Sprint 26's `band_binding`. In particular $\|D_F w\|=\|(1-F)w\|$ on $Q$.
Let $\gamma_-$ and $\gamma_{\rm red}$ be the infima of the norm ratios
of $1-F$ on $Q$ and of $D_F$ on $Z^\perp$, respectively. Write
$\epsilon=s.\epsilon$ and $t=(1+s.D\,s.C)\epsilon$. The imported choice gives
$$
 0<\epsilon\le1/4,\qquad 0\le t\le 1/1024,\qquad
 12(\epsilon+32t)t\le\epsilon.
$$

* At the two original uncompressed thresholds specified in §3, each gap
  is at least $16\epsilon/(25n)$. The kernel equals $Z$, has dimension four,
  and has zero minus part.
* For any fixed admissible selection and comparison constant, on the
  original sufficiently late grids each gap lies in
  $[701/1000,714/1000]\epsilon/n$.
* For every $\rho>0$, if $t\le\rho/14$, a tail depending on the selection,
  $B$ and $\rho$ puts both $n\gamma/\epsilon$ within $\rho$ of $1/\sqrt2$.
  This gives the sharp leading coefficient in the small-shift regime
  wherever the source bands are supplied. The exact finite minimum at
  fixed positive shift may depend on the graph.

The Lean predicate [bracket](../XuGap/Sprint78GapInterval.lean#L18) expresses
the two lower bounds on all vectors and supplies one nonzero vector for
both upper bounds. It avoids a convention about infima over empty sets.

## 1. Trial geometry on the final graph

Use $A=\mathrm{trialPlus}$ and $W=\mathrm{trialMinus}$. The original
`word_trials`, `occupied_difference`, `settled_price`, `direct_trials`,
`complement_both` and `base_rank` give the following data before the call
to `shifted_lower` in BandCount.
$$
\begin{aligned}
 &A\subset P,\quad W\subset Q,\quad \dim A=6,\quad \dim W=2,
 \quad \dim P=\dim F+4,\\
 &n\|Fp\|\le t\|p\|\quad(p\in A),\qquad
 n\|(1-F)b\|\le t\|b\|\quad(b\in W),\\
 &\|x\|\le6n\|Fx\|\quad(x\in A^\perp\cap P),\qquad
 \|y\|\le6n\|(1-F)y\|\quad(y\in W^\perp\cap Q).
\end{aligned}                                                     \tag{1}
$$
In particular the low bounds use the original $n(a+\eta)\le t$.
The proof reconstructs (1) without using the old final gap.

Put $H=F\cap W^\perp$, $V=PH$, $L=P\ominus V=H^\perp\cap P$.
Then $F=FW\oplus H$ orthogonally. The low bound makes $F|_W$ injective.
The opposite complement bound gives $\|u\|\le6n\|Pu\|$ on $H$.
Indeed $F$ on $Q\cap W^\perp$ has norm at most
$\sqrt{1-(6n)^{-2}}$, and its adjoint controls $Qu$ since $Qu\perp W$.
Thus $\dim L=6$. These are the facts used from Sprint 26's
`regular_floor` and `trial_two_to_six`.

For $p\in A$ choose $u\in H$ with $Pu=(1-L)p$. Then
$$
 \|(1-L)p\|^2=|\langle u,Fp\rangle|
 \le 6t\|(1-L)p\|\,\|p\|.
$$
So $\|(1-L)|_A\|\le6t$. The dimensions agree and $6t<1$.
The reverse bound follows by taking the adjoint of the invertible
projection between the two spaces. Orthogonal splitting then gives
$$
                          \|A-L\|\le 6t .                         \tag{2}
$$
See [receiver_chord](../XuGap/Sprint78ReceiverAngle.lean#L64). This
estimate controls the motion of the six-dimensional test space before
any four-dimensional kernel has been identified.

## 2. The original neutral columns stay paired

Write $w_i=\mathrm{initial}\ n\ i$ and
$J=\mathrm{gridJ}\ \mathrm{physicalJ}$. With the original `toPhysical`
phases and the minus sign in `gridJ_apply`, $Jw_1=w_0$, $Jw_0=-w_1$.
The two vectors have norm one by `unit_opposite`. The physical field
identities give $J^2=-1$ and
$\langle Jx,Jy\rangle=\overline{\langle x,y\rangle}$. It follows that
$Jx\perp x$ and $\|Jx\|=\|x\|$ for every $x$.

The range of `onFields (d.H+d.C₀)` is $F$. Its stability under $J$
follows from the actual `d.transport`. The complement $W^\perp$ is stable
by the two column identities. Since $P$ is stable, so are $H$ and $L$.
The corresponding orthogonal projectors commute with $J$. In particular
$T=LF$ is complex linear and commutes with $J$. For $a,b\in\mathbb C$,
$$
 \|T(aw_0+bw_1)\|^2=(|a|^2+|b|^2)\|Tw_1\|^2.
$$
Thus, for **either** $i$, the effective number $m$ obeys
$$
 m=n\|LFw_i\|,\qquad n\|LFw\|=m\|w\|\quad(w\in W),\qquad 0\le m\le t .       \tag{3}
$$
The last bound uses $Lw=0$ and (1). This includes $m=0$. See
[receiver_scalar](../XuGap/Sprint78NeutralPair.lean#L90) and
[actual_witness](../XuGap/Sprint78OppositeWitness.lean#L69).
The proof uses pairing of the **projected** response. It requires no
independence or orthogonality hypothesis on the Taylor errors.

## 3. What the original uncompressed thresholds buy

Write $R_i=\mathrm{reader}\ n\ i$ and
$V_i=\mathrm{sample}\ n\ (\mathrm{neutralResponse}\ i)$. The two
thresholds in [pairDelay](../XuGap/Sprint78OriginalGrid.lean#L18) come from
`common_gram preferred_gram` and `response_error (2*B+s.D) s.ε s.shift.1`.
The latter applies to the very same $d.F,d.\mathrm{width}$ by `band_moved`.
For $n$ at least their maximum, the six-column error $r_G$ satisfies
$6r_G\le1/2$. The two original neutral columns satisfy
$$
 \|R_i\|^2\ge11/12,\qquad
 n\|D_F w_i-\lambda V_i\|\le\epsilon/32,\qquad
 \lambda=\frac{\mathrm i\sqrt2\,\epsilon}{2n}.
                                                                    \tag{4}
$$
The grid identity `response_grid` gives
$\langle R_i,V_j\rangle=\delta_{ij}\|R_i\|^2$.
The existential `responseDelay` inside `ready` supplies only the
compressed `responseBound`. The stronger estimates (4) require the two source thresholds.
Their maximum works on the original grid sequence.

For a general per-column error $\delta$, test $D_Fw_i$ by $R_i$.
Sprint 26's `charged_mixed` bounds the regular-column correction by
$6t^2$ after scaling by $n$. By (3) this single test gives
$$
 m\ge (\epsilon/\sqrt2)\|R_i\|-\delta-6t^2.                         \tag{5}
$$
The two-dimensional superposition causes no further loss. This is
[diagonal_receiver](../XuGap/Sprint78DiagonalRead.lean#L63).

For $0<g<1/6$ and $0\le\sigma\le m$, a sufficient price for the opposite
floor $g/n$ is
$$
             g^2(1+36t^2-36g^2)\le\sigma^2.                       \tag{6}
$$
This is exactly Sprint 26's `response_opposite_gap` at high floor
$1/(6n)$, low ceiling $t/n$ and response floor $\sigma/n$.
For clarity, in $x=Fw+u$ with $w\in W,u\in H$, put
$z=\|V P x\|$, $R=\|V P Fw\|$ and $q=\|LFw\|$. Then
$\|u\|/(6n)\le z+R$, $q^2+R^2\le(t/n)^2\|w\|^2$ and
$q\ge(\sigma/n)\|w\|$. Completing the square as in
`triangular_gap` yields $(g/n)^2(\|u\|^2+\|Fw\|^2)\le z^2+q^2$.
Adjoint duality transfers the resulting plus bound on $F$ to $1-F$
on $Q$. The full reduced bound has the same constant by
`overlap_full_gap`. Positivity excludes minus zero modes and the index gives four plus zero modes.
For $p\in A$ perpendicular to the lost two-space $A\cap Z^\perp$,
`trial_plus_gram` gives $\|p\|^2\le(1+36t^2)\|Zp\|^2$.

Taking $a=\sqrt{11/24}-3/64$, (4) and (5) give
$\sigma=(a+1/64)\epsilon-6t^2\le m$. The original small-shift
inequality gives $\sigma\ge(a+3t/16)\epsilon\ge a\epsilon(1+18t^2)$. Thus (6) holds for $g=a\epsilon$.
This proves [original_band](../XuGap/Sprint78OriginalGrid.lean#L37),
including the kernel and Gram conclusions, and the literal
[three_fifths](../XuGap/Sprint78OriginalGrid.lean#L50) corollary.
The next two sections improve the coefficient further.

## 4. A two-sided test that also detects a zero

The [effective_bracket](../XuGap/Sprint78GapInterval.lean#L25) holds already
under (1) with the actual pairing. For either gap it gives
$$
                 \frac{m}{1+18t^2}\le n\gamma\le\frac{m}{1-t^2}. \tag{7}
$$
For $m>0$ the lower bound follows from (6) with $g=m/(1+18t^2)$ and
$\sigma=m$. Indeed $g\le t<1/6$ and $(1+18t^2)^2\ge1+36t^2$.
For $m=0$ the lower bound is trivial.

For the upper bound take $w=w_1$ and solve $Pu=(1-L)PFw$ in $H$.
Set $y=Fw-u\in F$. The two terms are orthogonal and $Py=LFw$.
Consequently
$$
 \|y\|\ge\|Fw\|\ge\sqrt{1-(t/n)^2}\ge1-t^2,
 \qquad \|Py\|=m/n\le t/n .
$$
In particular $z=Qy$ is nonzero. Since $y\in F$,
$\|z\|^2=|\langle Fz,y\rangle|\le\|Fz\|\,\|y\|$.
Squaring, using Pythagoras in $F$ and $P$ and subtracting gives
$$
                \|y\|\,\|(1-F)z\|\le\|Py\|\,\|z\|.
$$
The vector $z$ belongs to $Q\subset Z^\perp$ and
$\|D_F z\|=\|(1-F)z\|$. This proves the upper bound on both infima.
In particular a zero effective reading produces an actual opposite
zero vector. No spectral minimizing vector was assumed. The key steps
are [cancellation](../XuGap/Sprint78ReceiverAngle.lean#L23) and
[opposite_vector](../XuGap/Sprint78OppositeWitness.lean#L15).

For a positive reading the ratio of the upper and lower endpoints of
(7) is at most $(1+18/1024^2)/(1-1/1024^2)<1.000019$. This relative
precision refers to the **measured effective reading** $m$.

## 5. Projection of the full colour response

Use the second of the two original ordered columns, $i=1$. At every
vertex the shifted colour in `neutralResponse 1` is the positive
reader minus a lower-colour spinor with the same spin and conjugated
profile. The latter has the same norm. It is orthogonal to every
positive column by colour, to every negative ground column by spin,
and to the neutral columns by colour. These are pointwise equalities,
so the counting samples satisfy
$$
              AV_1=R_1,\qquad \|V_1\|=\sqrt2\,\|R_1\|.           \tag{8}
$$
See [response_projection](../XuGap/Sprint78FullResponse.lean#L74).
This uses all six preferred directions. The diagonal and crossed
identities for the two readers alone would leave the other four
components undetermined.

Set $X=\lambda V_1$, $Y=D_F w_1$ and $v=\|R_1\|$.
Since $L\subset P$, $LY=LFw_1$. Use (2) **on the leading signal**
and apply contractivity of $L$ to the error. By (8),
$$
\begin{aligned}
 |m-\epsilon v/\sqrt2|
  &\le n\|L(Y-X)\|+n\|(L-A)X\|\\
  &\le \delta +6t\epsilon v,\qquad n\|Y-X\|\le\delta .
\end{aligned}                                                      \tag{9}
$$
This is [effective_error](../XuGap/Sprint78EffectiveError.lean#L26). In
particular, at exactly (4), $v\ge9574/10000$ and $1/\sqrt2>7071/10000$.
The rational check
$$
 (7071/10000-6/1024)(9574/10000)-1/32
       \ge (16/25)(1+18/1024^2)
$$
gives the bound $16\epsilon/(25n)$ by (7).
[frozen_pair](../XuGap/Sprint78PairedBand.lean#L15) uses the same
`pairDelay` as the direct diagonal proof.

## 6. The original grid sequence and sharpness

Fix $0<r\le1/8$. For the single preferred index `readingColumn 1`,
`preferred_gram` gives an entry error at most $C_G/n$.
The moved comparison and `response_taylor` give the scaled error
at most $(|2B+s.D|+C_T)/n$. The constants are uniform in word width.
After the maximum of integer thresholds strictly above
$C_G/r$ and $(|2B+s.D|+C_T)/(r\epsilon)$, we have
$1-r\le v\le1+r$ and $\delta\le r\epsilon$. The weight bound follows
from $|1-v^2|\le r$ and $v\ge0$.
[fine_readings](../XuGap/Sprint78FineDelay.lean#L15) proves these
statements from the original sources.

Put $c=1/\sqrt2$. Since $0\le c-6t\le c+6t\le1$, (9) implies
$$
          (c-6t-2r)\epsilon\le m\le(c+6t+2r)\epsilon.
$$
Using (7), with $e=6t+2r+18t^2$, gives
$$
             c-e\le n\gamma/\epsilon\le c+e.                       \tag{10}
$$
For the left inequality expand $(c-e)(1+18t^2)$ and use $c-e\le1$.
For the right inequality expand $(c+e)(1-t^2)$ and use $c+e\le18$.
See [calibrated_tail](../XuGap/Sprint78Calibration.lean#L49).

In [original_grid_window](../XuGap/Sprint78Calibration.lean#L65),
take $r=1/20000$. The bounds $7071/10000<c<7072/10000$ and
$t\le1/1024$ place the interval in (10) inside $[0.701,0.714]$.
Choose the original frequency $K=3^j$ with $s.J\le K$.
The existing `original_sizes` gives readiness for all $n=32\cdot3^i3^l$
once $l$ is large enough, uniformly in $i$. Raising that lower
threshold until $3^l$ also exceeds the threshold for (10) proves the
result on the same grid family. The kernel assertion of §3
holds on the common tail by also taking the maximum with
[original_grid_tail](../XuGap/Sprint78OriginalGrid.lean#L65).

For [sharp_tail](../XuGap/Sprint78PairedBand.lean#L37), choose
$r=\min(\rho/4,1/8)$. Since $18t^2\le t$, the condition
$t\le\rho/14$ gives $e\le7t+2r\le\rho$. The upper witness excludes
every larger leading constant along any supplied family with $t\to0$
and grid errors tending to zero in these relative units.

The selection constraint itself permits arbitrarily small positive shifts.
For fixed $C=s.C,D=s.D$, keep the link, path and profile controls and
replace $\epsilon$ by $a\epsilon$ with $0<a\le1$. Then $t$ becomes
$at$, and the quadratic left side of the small-shift inequality scales
by $a^2$ while the right side scales by $a$. The readiness thresholds
and the patch must be taken for that selection. This last observation
is an explanation of the quantifiers. The Lean theorems accept the
given selection and never alter the supplied configuration.

At fixed $t>0$, enlarging the grid alone leaves the $6t+18t^2$ term.
The estimates do not identify an exact universal fixed-shift optimum.
The finite theorems also do not produce the interacting stationary
history, uniform comparison bounds for a physical ensemble, or the
marked and vacuum normalizations needed downstream.

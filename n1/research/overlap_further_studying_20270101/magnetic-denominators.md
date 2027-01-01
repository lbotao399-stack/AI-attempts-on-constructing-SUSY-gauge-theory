# Common magnetic and thermal denominators before the trace identity

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This note treats the auxiliary magnetic
box at **each physical size**, as in
[Vacuum §§1–3](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md).
It differs from the fixed probe box used in
[Magnetic comparison](magnetic-comparison.md).

## 1. Result

Use the original fixed-ratio history of
[Same vacuum §§1–2](same-vacuum.md) with $L=3^k$.
The spin signs in A are all negative and the links are
periodic. In P use periodic spin and transitions
$\Omega_1=\mathrm i\sigma_1$, $\Omega_2=\mathrm i\sigma_2$
in the first two directions and identity otherwise.
All parameters are those of A, in particular
\[
 \delta=R_x t,\quad R_x=\frac{x}{8(1+\log x)^{30}},
 \qquad D^B_{i,N}(t)=e^{-u_0(t)}\mathcal Z_B(\beta_N(t)-2\kappa_{\rm collar}),
                   \quad B=A,P .
\]
The period is $d=3^i$, $V=(n_0 d)^4$ counts terminal sites.
There are constants $M,H_*>0$ independent of $i,N$ such that
for both ensembles
\[
  \sup_{|z|<1}|D^B_{i,N}(z)|\le e^{M V},\qquad
  \max_{|t|\le1/8,\ t\ {\rm real}} D^B_{i,N}(t)
           \ge e^{-H_* V}.                                         \tag{1}
\]
For real $|t|\le1/8$ and every $0<\gamma<\log 2$,
\[
  0\le D^P_{i,N}(t)\le D^A_{i,N}(t)
                         +\exp(C_\gamma V-\gamma N).               \tag{2}
\]
At fixed $i$ the limiting inequality contains no error.
In (1) the maximizing arguments can differ. Nevertheless
one can select the **same** displacements, depths and
periods for both bounds of [Vacuum window (2)](vacuum-window.md).
On these periods the normalized log of the ratio
$\mathcal Z_P/\mathcal Z_A$ has a convergent Taylor expansion
on a common disk of radius $c/V$ in displacement, with
the bounds in §5. This statement precedes any calculation
of the trace coefficient or vacuum energy.

## 2. The comparison of unmarked rows

The two transitions commute by conjugation. On color
coordinates they are the real diagonal signs
$(1,-1,-1)$ and $(-1,1,-1)$. The occupied paired
orientation of [Measure §§1–3](../overlap_adjoint_20261205/measure_and_chiral.md)
therefore gives a nonnegative vacuum marginal, with zero
allowed at a rank mismatch. For the charge rule put the
two transitions on crossing links. The plaquette cocycle
has just $b_{12}=1$. The index in
[Center index](../overlap_adjoint_20261205/nonabelian_center_index.md) is zero
modulo four. The spin signs there can be moved by continuous
unitary twists of the shifts since the plaquette gap stays
open and the rank is integral. This charge statement is
specific to this choice of flux. The vacuum sign itself
also follows by the paired basis and doesn't require the
index formula.

We spell out how the same-scalar estimate applies to the
actual rows. Use $n_s=n_0 d L^s$, $V_s=n_s^4$,
$\nu_s=n_s/b_s$ and $T_s=\nu_s^{3/4}$. Take $C_L$ in
$n_0\ge C_L b_0$ sufficiently large before increasing $x$.
For the physical integral use $W_s=w_s$, and for the
auxiliary centered heat integral the fixed-ratio allowance
of [Reflection rate §2](reflection-rate.md). For the latter
use $h_s=h$ and the four-filter spin column of Same vacuum
§1. The two differences for the scalar-pair complement only
use $P=2$ on the slot moment. In (3) there $\lambda_s=L$
and the primary wave and gauge tests are the original two
mesh readings. The proof there applies with the fixed
constants and powers of [Pair step §§1–2](../overlap_adjoint_20261205/overlap_gram_step_dec25.md).
For each law keep its own A numbers, even in P.

At each step identify records inside a common lift, including
the actual negatives in [Deleted tests §§4–6](deleted-tests.md).
Use one constant color frame per sheet and the matching
spin signs. Every closed cycle inside a lift has trivial
transition. A central ambiguity of a sheet representative
cancels in conjugation and in adjoint letters. Choose the
same sheet consistently along the lifted edges. The actual
predictors, tree orders, window restrictions and conditional
choices commute with this identification. A set with fewer
than $c_L\nu_s$ covering balls lies in such a lift for a
sufficiently small $c_L$. The estimate uses the entire
read before any label collapse, so a send to a remote
site or a read of a failed test is counted also.

Write $d_s$ for the difference of the aligned output
arrays, including the costs of discarded large supports,
in the regular and forced norms divided by $W_s$. Do not
compare absolute normalizations in $d_s$. We have
\[
         d_s\le C_L e^{-2cT_s}+C_L d_{s+1},                         \tag{3}
\]
with zero incoming difference at startup. Here are the two
terms.

* With the A input on a common lift, differences on long
  records cost a spare cover exponent at output in Physical
  step §§3–5 or the heat estimate. For restricted kernels
  on short records cut resolvent columns at a fraction of
  $n_s$ and use the boundary residual argument of Same
  vacuum §4. The varying spin periodization can cost
  $C_L x_s^{C_L}e^{-c_L n_s^{3/4}}$. This fits within
  $W_s e^{-2cT_s}$ because $n_s\ge C_L\log^2 x_s$.
  The same comparison holds on diagonal log entries in
  the extracted scalar. The heat entry uses the path
  bounds of Reflection rate §1, including its trace.
* On an input difference use one occurrence in the positive
  sums with the old choices held. There is no need for
  vanishing readings on that input. A scalar can cost
  $C L^4$ counting children. The open ends obey the
  undifferenced column bounds, the constant same-type
  pair costs $O(L)$, and all other occurrences have the
  extra small factor of Physical step §4 or a seed reserve.
  The upper allowance for a forced term can be increased
  to a small multiple of $W_{s+1}$ for this estimate,
  with its incidence on the failed set retained. The
  pair and kinetic adjustments are fixed at their A
  values. Unremoved P readings stay in the arrays.
  Use $W_{s+1}\le 2W_s$.

Since $T_{s+1}\ge (L/2)^{3/4}T_s$, iteration gives
$d_s\le e^{-cT_s}$ after increasing the initial lower
threshold for $\nu_0$. In particular the differences fit
within the reserved input balls. This justifies the
induction used in taking one actual occurrence in (3).
The same bound, without dividing by $W_s$, holds for the
difference of the emitted scalar per root. Indeed its
constant extraction also preserves the lift until the
coefficient has been read. The heat and physical bounds
are each relative to their corresponding A integral.
Writing $\Delta=u_0^P-u_0^A$ for the sum of these scalar
differences and using a tilde for the heat law gives
\[
       |\Delta|+|\widetilde\Delta|
            \le C\sum_s V_s e^{-cT_s}\le C' V.                    \tag{4}
\]
For the physical law this argument works on the complex
disk with the trial-independent choices of Same vacuum §1.
The compensated terminal ket is bounded by $e^{C V}$ as
there, with (4) paying for the switch to the A scalar.
This proves the first half of (1).

## 3. Returning from the auxiliary integral

Change one seam at a time in the microscopic integral
(2) of Reflection rate, putting the axis being changed
in the role of time. The other seams act at equal times,
with the same real orthogonal action on both rows.
In the half-integral of Reflection rate §4 the current
exit seam changes a string of $b$ crossing channels by
$\epsilon^b\operatorname{Ad}(\Omega)^{\otimes b}$
with $\epsilon=1$ for antiperiodic spin and $-1$ for
periodic spin. Cut-face vectors are rotated by the unitary
conjugation action. This follows by setting the crossing
links to identity on the two negative rows as there,
with the transition at the exit kept explicitly.
The conjugation actions along the transverse cuts commute
with this one. The half-integral is unchanged in the
interior, including the ordered mass factor. Cauchy–Schwarz
on the sum over strings bounds the absolute value by the
untwisted value on this axis with the same transverse seams.
Do this four times and take the product-formula limit.
Thus $|\widetilde{\mathcal Z}_P|\le\widetilde{\mathcal Z}_A$
for the heat law. We now compare the two laws in P
**after** their respective A extractions.

Let $s_*$ be least with $L^{s_*/5}\ge N$.
For all sufficiently large $N$ we have $s_*<N-1$ and
$T_{s_*}\ge c N^{15/8}$ since
$\nu_s\ge\nu_0 (L/2)^s\ge\nu_0 L^{s/2}$.
By Reflection rate (4) the A arrays of the two laws
differ at this level by $C2^{-(N-s_*)}$ in absolute
norms. Use (3) twice. The P arrays at that level then
differ by at most
\[
               C 2^{-(N-s_*)}+C e^{-c N^{15/8}} .
\]
There is no heat entry below this level. The transfer
there uses the identical P law at the held arguments
with different A trial parameters. Its derivatives on
the segment of these trials and arrays cost at most
$C_L x_s^{C_L}$ by the one-occurrence estimate in (3)
and Cauchy on the numerical disks. For clarity, one
can take radii an inverse power of $x_s$ for scalar
parameters and for regular array changes inside a
fixed fraction of $W_s$. For forced arrays distinguish
one changed occurrence on its own incidence set, using
the reserve of (3). All changes in clips here are
changes of coefficients with fixed thresholds. The
two parts of the fitted shift and the waves have the
same polynomial times $2^{-(N-s)}$ bounds by the
A contraction. Keep both emitted scalars. Propagation
through $O(\log N)$ steps with $x_s\le C(1+\log N)$
costs at most $\exp(O(\log N\log\log(N+3)))$. Hence
for any $\gamma<\gamma'<\log2$ the absolute differences
of the arrays and emitted scalar densities through
$s_*$ are bounded by $C_{\gamma'}e^{-\gamma' N}$
for either seam law.

For the scalar switch in (4) this gives
\[
 \begin{split}
 |\Delta-\widetilde\Delta|
 &\le C_{\gamma'} e^{-\gamma' N}\sum_{s<s_*} V_s
          +C\sum_{s\ge s_*}V_s e^{-cT_s}\\
 &\le C_{\gamma} V e^{-\gamma N}.                                  \tag{5}
 \end{split}
\]
Here $V_{s_*}\le V (L N^5)^4$. The second sum is
estimated with its geometric growth in the negative
exponent, and includes the original heat entry.
At level zero distinguish a single changed array
or clipped-price coefficient in the absolute ket
sum, with all reference probability arguments fixed.
Its integrated cost is bounded by
$C_{\gamma'} V e^{C V-\gamma'N}$ after the respective
own scalar extractions. Multiply by $e^\Delta$ and
$e^{\widetilde\Delta}$ in the two P expressions and
use (4)–(5). The resulting difference is bounded by
$\exp(C_\gamma V-\gamma N)$. The same estimate in A
has no scalar switch. Together with the heat inequality
this gives (2), enlarging $C_\gamma$ to include the
finitely many smaller depths. Only the integrated
vacuum has been used here.


## 4. Magnetic lower tests at all sizes

First let $0\le i<k$ and restrict terminal links in P
to chord distance below $1/x$ from identity on a period.
Extension by conjugation preserves this neighborhood.
Each color has at least one sign change, so the flat
band has no zero mode and $|p|\ge\pi/n$, $n=n_0 d$.
The sum $n^{-4}\sum |p|^{-2}$ on any of the three
meshes stays bounded. Therefore on this patch the same
plus-chart graph estimate as in Same vacuum §2 applies,
with overlap at least $(c/(2n))^{6V}$. In detail the
projector change costs $C_L/x$ in absolute row and
column norms and multiplication on both sides by
the free inverse gives graph change at most
$C_L n^2/x$. The folded flat estimates are componentwise
on the three shifted meshes. The conjugation bound for
one letter uses the bounded graph row in square norm.
There are no failed predicates on the patch. The regular
exponential correction relative to the nonzero overlap
has distance from one at most
$\exp(C_L V(1/x+w_0))-1\le1/2$, since
$n\le C'_L b_0$. In using (3) here the unmarked difference
has the factor $w_0$. The gauge price, Haar patch volume
and (4) cost at most $e^{C V}$ in the reciprocal with
$x,L$ now fixed. Outside the patch the averaged marginal
is nonnegative. This proves $D^P_{i,N}(t)\ge e^{-A_0 V}$
on these boxes throughout the real eighth interval.

The extension to arbitrary $i$ does not need to divide
by a limiting magnetic value. Match $(i,N,t)$ to
$(i-k,N+1,y)$ at $t=(\beta'_1(y)-x)/R_x$ as in
Same vacuum (1). The bare P links, transitions, spin
signs, Haar volumes and plaquette weights are exactly
the same in those two descriptions of a single lattice.
The two removed constants are those of A. Hence
\[
        D^P_{i,N}(t)\ge e^{-\eta V} D^P_{i-k,N+1}(y),
      \qquad |y|\le 1/8,\quad |t|\le1/4 .                         \tag{6}
\]
In this formula the arguments are real. In particular
no shifted P coupling has been solved for. Take
$\theta=1-\log4/\log7>L^{-4}$ and $H_*\ge A_0$ so large
that $\theta(M+H_*)>M+\eta+H_*/L^4$. If the real
eighth-interval maximum at $(i,N)$ were below
$e^{-H_* V}$, apply the strip bound to
$D^P_{i,N}((e^z+e^{-z})/16)$, $0\le\Re z\le\log7$.
The outer ellipse lies inside the unit disk and
the real quarter interval is covered through $\Re z=\log4$.
This bounds (6) from above by
$\exp((M-\theta(M+H_*))V)$, contradicting the induction
hypothesis at $i-k$ for an appropriate $y$. This proves
(1), taking the larger constants with A.

## 5. One selection and the observable derivative

For each $i$ and all nonnegative integer shifts of the
cutoff index extract both compact limits on the disk.
By (1) none is identically zero. On the real eighth
interval (2) implies that $D_i^P/D_i^A$ extends
analytically at the zeros of $D_i^A$, because the
order in the numerator must be at least the order in
the denominator. No claim about convergence of the
cutoff quotient at a common zero is needed.

At the unshifted depths apply Vacuum window §§2–4
to $B_{D^A_i}+B_{D^P_i}$. The integrals of the square
roots are uniformly bounded by the sum of the two
separate bounds. Fatou on the prefix averages works
for any prescribed infinite sequence of periods.
Thus for almost every $t\in(0,1/8)$ and any $\epsilon>0$
there are $c,H>0$ and a set of indices of upper relative
density at least $1-\epsilon$ in that sequence on which
both denominators are at least $e^{-HV}$ and the two
log changes on $|z|\le c/V$ are bounded by one, at the
limits and after onset on the chosen depths. In particular
for $r_{i,N}=\mathcal Z_P/\mathcal Z_A$,
\[
 \begin{split}
    e^{-(H+M)V}&\le r_{i,N}(t)
         \le 1+e^{(C_\gamma+H)V-\gamma N},\\
    \left|\partial_t^a\log r_{i,N}(t)\right|
          &\le 2a!(V/c)^a,\qquad a\ge1 .                          \tag{7}
 \end{split}
\]
Use (2) for the first line and subtract the two logarithms
before Cauchy for the second. The derivative estimate holds
also for the limiting ratio. In the physical volume
$\mathcal V=d^4$ the first response per volume is bounded
by $2n_0^4/c$. In particular on these boxes we have
the actual Wilson measurement
\[
  \partial_\delta\frac{-\log r_{i,N}}{\mathcal V}
  =\frac{\partial_\delta\beta_N}{\mathcal V}
       \left(\langle P_N\rangle_P-\langle P_N\rangle_A\right),
  \qquad P_N=\sum_p(1-\tfrac12\operatorname{Tr}U_p).                \tag{8}
\]
Use the respective lifted plaquettes. All collar and
fermion factors in the original integrand are independent
of $\beta_N$. Differentiation of the two finite integrals
therefore gives (8) exactly, including cancellation of
the two constant terms and of the common $u_0$.
The volume in (8) is the same in the two measurements.
The cutoff limit of (8) follows locally at a selected
$t$ by compact analytic convergence. Equations (7)–(8)
do not fix its limit as $d$ increases. In particular a
bound on the derivative of the ratio does not identify
the stress-tensor coefficient of the bare insertion.

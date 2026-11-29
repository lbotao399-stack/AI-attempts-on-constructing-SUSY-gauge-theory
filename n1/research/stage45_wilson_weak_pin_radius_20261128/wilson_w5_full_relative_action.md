# Global relative quadratic action for the actual normalized W5 kernel

Keep the original corner-rooted Wilson input and the full
normalized averaged gauge kernel. Write \(S_g(V,u)\) for the
dimensionless Wilson plus kernel action, with its exact
retained-link-independent flat vacuum displayed separately.
Here \(u\) are the original principal nonforest angles about
the staircase \(E(V)\). Write \(v_*(V,g)\) for the actual
small stationary angle of this complete function. On
a fixed sufficiently small real intrinsic coarse curvature
domain, at all sufficiently small \(g>0\), and on the entire
real compact principal domain of \(u\), one has
\[
   c\|u-v_*\|_2^2
    \le S_g(V,u)-S_g(V,v_*)\le C\|u-v_*\|_2^2 .              \tag{1}
\]
The constants are uniform in volume and holonomy. The
proof allows the arithmetic path average to be zero. It is
a scalar gauge estimate before the pinned Majorana
integration.

## Relative original forest geometry

Use \(U=E(V)e^{iu\cdot\sigma/2}\),
\(U_*=E(V)e^{iv_*\cdot\sigma/2}\), and \(w=u-v_*\).
Write \(D\) for a fixed multiple of the coarse intrinsic
curvature bound plus \(\|v_*\|_\infty\). At the stationary
field every fine face chord and every normalized gauge
pin defect is at most \(CD\). The actual stationary
estimate makes \(D\) small uniformly.

For each oriented fine face let \(F_p(U)=U_p-I\) in
fundamental quaternion coordinates. For each retained
bond with average \(q\), \(a=|q|\), and retained
unit quaternion \(v\), put \(X_e=\sqrt a(v-q/a)\) when
\(a>0\) and \(X_e=0\) at \(a=0\). On the full domain
\(\|X_e\|\le2\) and \(\|X_e\|^2=2(a-v\cdot q)\).
The vector is real analytic as long as \(a\) is bounded
away from zero. It is a device to measure the exact
classical part of the kernel action in the [identity
for that action](wilson_w5_intrinsic_classical_match.md).
It changes no path or probability factor.

A useful local difference estimate is obtained by filling
a fixed path comparison by elementary plaquettes. Consider
any two equal-endpoint paths in a W5 collar. The difference
of their transports is a finite sum of a face chord
\(U_p-I\) multiplied on both sides by literal unitary
words in that collar. Use the same fill at \(U\) and
\(U_*\). Subtracting their sums gives the local bound
\[
   C\sum_{\rm collar}\|\Delta F_p\|
           + CD\sum_{\rm collar}|w_e| ,
                                                                  \tag{2}
\]
where \(\Delta=U-U_*\) on the relevant word function.
Indeed the first term uses the changed face itself, and
every changed side word in the second term multiplies a
baseline face of size \(CD\). Unit links satisfy the
global increment bound \(C|w_e|\) on the full principal
domain. This is an exact algebraic subtraction estimate
at real compact fields.

Apply (2) to the normalized pin versus the thin transporter
\(T_e\). For a collar where all relevant \(|w_e|\le r_0\),
with \(r_0\) a fixed small number, \(q\) is within a fixed
small neighborhood of its unit baseline direction,
so \(a\ge1/2\). Normalize \(q=T_e+\xi\) by its norm.
The difference \(q/a-T_e\) is analytic in \((T_e,\xi)\),
and vanishes for \(\xi=0\) along the unit \(T_e\) manifold.
Its variation is bounded by \(C|\Delta\xi|+
C|\xi_*||\Delta T_e|\) there, by the integral of its
first derivative in \(\xi\). Equation (2), summed over
the original 81 paths, bounds \(\Delta\xi\) and
\(|\xi_*|\le CD\). Next,
\(v-q/a=X_e/\sqrt a\). Its variation is at most
\(C|\Delta X_e|+CD|\Delta a|\), since \(X_*\) is small.
The latter variation is \(O(\sum |w_e|)\) by the
finite path formula. This proves
\[
 |\Delta T_e|\le C|\Delta X_e|+
         C\sum_{\rm collar}\|\Delta F_p\|
          + CD\sum_{\rm collar}|w_\ell|                    \tag{3}
\]
on the local small region.

For a collar containing one \(|w_\ell|>r_0\), use the
absolute bound \(|v-T_e|\le C(|X_e|+\sum|F_p|)\)
from the quaternion identity (3) of
[the compact body proof](wilson_full_compact_pinned_body.md).
Use that bound at both fields, and separate the actual
differences from the baseline terms. Each baseline term
is \(O(D)\) and is bounded by
\(CD r_0^{-1}\sum_{\rm collar}|w_\ell|\).
This proves (3) also in that collar, with a fixed
larger constant. No smoothness of \(X\) is needed at
zero average or at the rough angles.

For an interior fine nonforest edge, apply (2) to its
root–link cycle and the trivial rooted path. For a
crossing edge, use its two actual root paths and compare
to \(T_e\) in the same way, then use (3). The original rooted
gauges have already fixed the tree edges. This bounds
the fundamental chord of each changed nonforest link
by the right side of (3) with a fixed enlarged collar.
Since the baseline angle is small, the chord is bounded
below by a fixed multiple of \(|w_e|\) on the whole
principal ball. Near identity this is the inverse
logarithm bound. For larger angles the baseline lies
near identity and the chord has a fixed positive lower
bound. Summing squares gives
\[
 \|w\|_2^2\le C(\|\Delta F\|_2^2+\|\Delta X\|_2^2)
                     +CD^2\|w\|_2^2 .                       \tag{4}
\]
The last term is absorbed for small intrinsic curvature.
The reverse bound follows from the finite word Lipschitz
estimate for \(F\). For \(X\) use its local analytic bound
in the small collars and its uniform compact bound
everywhere else. Squaring and summing uses the same
finite incidence.

## Exact stationary subtraction of the full action

The bare Wilson price is a fixed multiple of \(\|F_p\|^2\),
and the classical kernel price is a fixed positive
multiple of \(\|X_e\|^2\). Subtracting the exact value
and first derivative of each square at \(v_*\) leaves
its square difference plus the pairing of its baseline
with the vector Taylor remainder. The baseline is \(O(D)\).
The vector remainder in a small collar is at most
\(C\sum |w|^2\) by uniform second derivatives. In a
remaining collar use the global compact bound and the
bounded first derivative at the baseline. Since one
\(|w|\) exceeds \(r_0\) and every angle is bounded,
the same \(C\sum |w|^2\) majorant holds. The
Taylor-pairing errors total \(O(D\|w\|_2^2)\).

Keep the exact denominator term of (2) of the
[matching proof](wilson_w5_intrinsic_classical_match.md).
Near the baseline its second derivatives are \(O(g^2)\),
by the uniform analytic normalization near \(a=1\).
Globally \(|\log Z(ta)-ta|\le C\log(2+t)\) for \(0\le a\le1\)
by the one-coordinate Haar formula. The subtracted
first derivative has the original local \(O(g^2)\)
bound. On a rough collar the total entropy remainder
is therefore at most \(Cg^2\log(2+t)\sum|w|^2\),
using the same positive threshold \(r_0\).
Sum the homogeneous linear terms from every square
and the entropy. They vanish by the actual normalized
stationary equation. The remaining action difference is
its positive squared difference plus a total error bounded
by \(C(D+g^2\log(2+t))\|w\|_2^2\).
Together with (4) and its reverse this proves (1).

This is a bound for the exact gauge exponent. The
Majorana conditional density and the full global
generated interaction require their own estimates.

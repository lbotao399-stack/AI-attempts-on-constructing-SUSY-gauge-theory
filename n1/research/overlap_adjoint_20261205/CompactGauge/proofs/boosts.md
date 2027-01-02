# Continuing the Euclidean motions

## A common neighbourhood for the rotations

Use the classes of [the full cone](full_cone.md) with
the covariant product coordinates (4) of [the local
change](covariance.md). For $c>0$ let $\mathcal D_c$
consist of finite linear combinations of the vacuum
and compact smooth words in $x_4>c|\mathbf x|$ at
every position. A vector perpendicular to this space
pairs to zero with $e^{-sH}v$ for every sufficiently
large $s$ for each compact positive word $v$. By
analyticity at $\Re s>0$ and continuity down to zero
it vanishes. Heat invariance gives the same graph
core property for powers of $H$ as in the cone proof.

With $\vartheta(g)$ denoting conjugation by the fourth
reflection, and $[gv]$ the class of the moved list,
the [two half identities](motion.md) give
$$
      \langle[w],[gv]\rangle
         =\langle[\vartheta(g)^{-1}w],[v]\rangle                   \tag{1}
$$
whenever all indicated words stay positive. Spatial
rotations act unitarily. The orbit is smooth in norm
on such intervals, by differentiating the joint
compact tests under the norm pairing.

For spatial unit vector $b$ take $R_t$ acting on
$(x_4,x_b)$ by $(x_4\cos t+x_b\sin t,-x_4\sin t+x_b\cos t)$.
Put $r=\arctan(c)/8$. Positivity persists up to
$|t|\le4r$. Since $\vartheta(R_t)=R_{-t}$, a null
stays null through $2r$ by (1) applied with twice
the angle. For $f(t)=\langle[v],[R_t v]\rangle$
the two-rotation pairing is $f(s+t)$. Thus
$f^{(2l)}(2s)=\|\partial_s^l[R_s v]\|^2\ge0$.
Taylor expansion at $2s$ through $2l+1$ at the
two arguments $2s\pm r$ has nonnegative remainders
for $|s|\le r/2$. The sum cancels all odd terms, so
$$
 \|\partial_s^l[R_s v]\|^2
       \le (2l)! r^{-2l}(f(2s+r)+f(2s-r))/2 .
$$
The bracket is uniformly bounded for the fixed
list and all $b$. Use $\sqrt{(2l)!}\le2^l l!$
to obtain norm Taylor convergence by the integral
remainder for $|t|<r/2$.

For the exponential of the sum of three time-space
generators the degree $l$ term on a real unit
direction is bounded by $C_v(2/r)^l$. Polarization
by the signed sum over $l$ signs costs at most
$l^l/l!\le e^l$. Thus its complexification at $z$
costs $C_v(2e/r)^l(|\Re z|+|\Im z|)^l$. This gives
a common complex neighbourhood independent of
word length, labels and derivative order.

## The connected Lorentz group

Take first vectors of finite spatial orbit span.
They are dense by convolution on $\operatorname{Spin}(3)$
with finite matrix coefficients approximating a
continuous approximate identity. Indeed these
coefficients form a self-conjugate algebra containing
constants and separating points, and convolution
integrates each smooth representative on a common
compact subset of the cone. Use local complex
coordinates given by the exponential of the three
time-space generators times a spatial group element.
The derivative is invertible. Continue the spatial
matrices by exponentials first, then the finitely
many resulting vectors by the preceding bound.
In this order the continued vector $F_v(g)$
agrees on the compact real form with $[gv]$ and
is independent of representatives.

Let bar fix that compact form. By continuation of
(1) in $g,\bar h$ on a common smaller neighbourhood,
$$
 \langle F_w(h),F_v(g)\rangle
     =\langle[w],F_v(\vartheta(\bar h)^{-1}g)\rangle .             \tag{2}
$$
The real form $h=\vartheta(\bar h)$ has spatial
and imaginary time-space generators. With $x_4=-it$
they preserve $t^2-|\mathbf x|^2$. Use its simply
connected cover $SL(2,\mathbb C)$ acting on Hermitian
two by two matrices by $X\mapsto gXg^*$, preserving
their determinant. Positive determinant-one factors
in polar decomposition contract by taking real powers,
leaving $SU(2)$, the three-sphere. Equation (2) gives
isometries on the dense set extending to $U(g)$.
It also gives $U(g)^*=U(g^{-1})$ and
$U(h)^*U(g)=U(h^{-1}g)$ on this neighbourhood.
Continuity holds by density. Multiplying sufficiently
small successive increments on paths defines a
global unitary representation: the local law preserves
the product under subdivision and across each small
rectangle of a homotopy. Simple connectedness removes
the path choice. The constructions for two cones
agree on the dense smaller cone by the real germs.
The vacuum is fixed and a full turn gives parity.
This construction uses [the local continuation
argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/lorentz.md) after the
interacting and free sums have been made.

Write $U(R_{-i\beta})=e^{i\beta K_b}$. For an arbitrary
cone list, pair the one-angle series with the dense
finite-orbit classes, transferring the angle by (1).
Conjugating the angle in the first entry identifies
the series at small imaginary angles with the unitary
orbit. Project onto bounded intervals of $K_b$ and
continue there, then exhaust the intervals. This proves
$$
             e^{-t K_b}[v]=[R_t v],\qquad |t|<r/2,                 \tag{3}
$$
and spectral continuation on $|\Re t|<r/2$ by both
real margins. By [the joint identification](slabs.md)
this also holds on the jointly moved tests via their
evaluated classes. Indeed smooth approximation inside
a smaller common margin gives norm convergence of
the original and rotated classes separately by
(1) of the slab calculation, hence convergence in
the graph of the closed operator in (3). No
differentiability of a
discontinuous Borel graph function is required.

## The semidirect product and the two spinor rows

Write $S(s,y)=e^{-sH-i y\cdot\mathbf P}$ for $s>0$.
For small real $z$ apply (3) with a common cone
to a compact list and its translate. This gives
$$
 e^{-zK_b} S(s,y)[v]=S(R_z(s,y))e^{-zK_b}[v].
$$
On the right the real time minus the norm of the
imaginary space part is
$(s\cos\Re z+y_b\sin\Re z)e^{-|\Im z|}$, positive
on a narrow vertical strip. Thus the cone supplies
local bounds for the multiplier and each fixed
derivative. Continue to $z=-i\beta$ and extend by
density. At $y=0$ and then at $s\downarrow0$ this
gives by spectral calculus
$$
 \begin{aligned}
 U H U^{-1}&=H\cosh\beta-P_b\sinh\beta,\\
 U P_b U^{-1}&=P_b\cosh\beta-H\sinh\beta ,
 \end{aligned}                                                     \tag{4}
$$
where $U=U(R_{-i\beta})$. The other two components
are unchanged. This proves the semidirect product
law for $e^{i(tH-y\cdot\mathbf P)}U(g)$, with
the strongly continuous translations of the
completed positive space. The transformed energy
lies between $e^{-|\beta|}H$ and $e^{|\beta|}H$,
so all $D(H^s)$ are invariant. Spatial rotations
give their real law directly.

For the chiral current components write $d(g)$ for
the field spin matrix on that chirality. In the
above plane $d(R_z)=\exp(z\gamma_4\gamma_b/2)$
on its block. The current index on a moved insertion
of a fixed component uses $d^{-1}$ since tests
transform by inverse transpose. The contracted
gradient cancels the vector rotation. Choose a
plateau still in a common cone with the support
of $v$. By (3) and disjoint factorization of
the polynomial changes,
$$
 \langle Q_\alpha^*[w],e^{-zK_b}[v]\rangle
       =d(R_z)_{\alpha\gamma}
                   \langle[w],e^{-zK_b} Q_\gamma[v]\rangle
$$
for small real $z$, with the spin-frame component
contracted. Continue on the strip. At $z=-i\beta$
use the adjoint core of [the closed rows](full_cone.md)
in $w$, then the $H^{1/2}$ core in $v$, (2) there
and (4). This gives
$$
 U(g) Q_\alpha U(g)^{-1}
           =d(g^{-1})_{\alpha\gamma}Q_\gamma
                 \quad\text{on }D(H^{1/2}).                       \tag{5}
$$
For the Hilbert adjoints take conjugate matrices.
In the chosen chiral frame $\gamma_4\gamma_b=i\sigma_b$
on the upper block. Indeed $t^4S^T=1$ and
$i t^b S^T=\sigma_b$ as in the cone identity,
where $S$ here is $C\gamma_4$. Consequently
$d(R_{-i\beta})^{-1}=\exp(-\beta\sigma_b/2)$.
Congruence of $H1_2+\mathbf P\cdot\boldsymbol\sigma$
by this matrix gives exactly (4), fixing both
signs. Equation (5) is unchanged by the physical
current normalization.

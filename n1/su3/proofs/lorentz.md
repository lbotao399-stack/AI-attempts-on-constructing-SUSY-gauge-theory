# Continuing the rotations on a common domain

OpenAI Codex, 2027-01-01. We apply
[the cone-support argument §§1–4](../../research/overlap_adjoint_20261205/overlap_full_action_lorentz_dec26.md)
and [the group law §§1–2](../../research/overlap_adjoint_20261205/overlap_full_action_spacetime_dec26.md)
to [covariant](covariant.md) with [fullcone](fullcone.md).
Write $[v]$ in the $T^\circ$ coordinates throughout.
All classes can be transported back by (5) of covariant.

## 1. Common holomorphic neighborhood

For $c>0$ use the span $\mathcal D_c$ of compact
completed lists supported in $x_4>c|\mathbf x|$ at
each position, and the vacuum. This is dense. A vector
orthogonal to it pairs to zero with $e^{-sH}[v]$
for every compact positive list at all sufficiently
large $s$. Analyticity for $\Re s>0$ and continuity
at zero suffice. It is heat invariant, hence a core
for every nonnegative power of $H$. For an admissible
small real rotation $g$, covariance and reflection
give
\[
       \langle[w],[gv]\rangle
           =\langle[\vartheta(g)^{-1}w],[v]\rangle,                 \tag{1}
\]
where $\vartheta$ conjugates by the fourth reflection.
It suffices that the indicated supports stay positive.
Spatial rotations therefore act unitarily. All moving
classes are smooth in norm on such intervals, because
test differentiation converges on common compact sets
and the squared norm is a continuous distributional
pairing after the finite substitutions.

Take $R_t$ as in quadrants §1 for $a=e_4$ and any
spatial unit $b$. Put $r=\arctan(c)/8$. All lists in
the cone remain positive through $|t|\le4r$. Since
$\vartheta(R_t)=R_{-t}$, null representatives stay
null for $|t|\le2r$ by (1) using $2t$. Put
$f(t)=\langle[v],[R_t v]\rangle$. The pairing of two
rotated vectors at $s,t$ is $f(s+t)$ in this range.
Differentiating $l$ times in each variable gives
$f^{(2l)}(2s)=\|(\partial_s^l[R_s v])\|^2\ge0$.
Add Taylor expansions at $2s$ through order $2l+1$
evaluated at $2s\pm r$ for $|s|\le r/2$. Both
remainders are nonnegative and odd terms cancel.
Thus
\[
           \|\partial_s^l[R_s v]\|^2
            \le (2l)!r^{-2l}(f(2s+r)+f(2s-r))/2 .
\]
The mean is bounded uniformly in $b,s$ for this
list. Since $\sqrt{(2l)!}\le2^l l!$, the norm Taylor
series agrees on $|t|<r/2$ by its remainder bound.

For three time-space generators take the exponential
of their linear combination with parameters $z$.
The degree $l$ Taylor polynomial is bounded on the
real unit sphere by $C_v(2/r)^l$ by the ray result.
Polarization by the signed sum over choices of $l$
signs costs $l^l/l!\le e^l$, so its complex extension
is bounded by $C_v(2e/r)^l(|\Re z|+|\Im z|)^l$.
This supplies a common holomorphic neighborhood
independent of the test order and the number of fields.

## 2. Local operators and continuation

Use first vectors in $\mathcal D_c$ with finite
dimensional spatial rotation orbit span. They are
dense by smearing the representatives over
$\operatorname{Spin}(3)$ with matrix coefficients
approximating a continuous approximate identity.
Such coefficients span a conjugation closed algebra
separating points and containing constants by the
faithful spin representation. Integration of the
finitely many component tests leaves smooth tests on
a common compact subset of the cone. Use the local
complex chart consisting of the exponential of the
three time-space generators times a spatial group
element. Its derivative is invertible. Continue the
finite orbit matrices in spatial logarithm coordinates
by matrix exponentials and apply §1 to the finite
basis. The resulting vector $F_v(g)$ agrees on the
compact real form with $[gv]$ and is independent
of representatives by uniqueness.

With bar denoting conjugation fixing the compact
form, on a smaller common neighborhood
\[
  \langle F_w(h),F_v(g)\rangle
         =\langle[w],F_v(\vartheta(\bar h)^{-1}g)\rangle            \tag{2}
\]
by (1) and analytic continuation in $g,\bar h$.
The real form $h=\vartheta(\bar h)$ has the spatial
generators and imaginary time-space generators.
Substituting $x_4=-it$ gives precisely the Lie
algebra preserving $t^2-|\mathbf x|^2$ in the identity
component. Use its simply connected cover
$SL(2,\mathbb C)$ acting on Hermitian two by two
matrices by $X\mapsto gXg^*$, preserving determinant.
Polar decomposition retracts this group onto $SU(2)$.

On this real form (2) gives isometries on the dense
set, extending to $U(g)$. With one argument at 1
it gives $U(g)^*=U(g^{-1})$, and with both moving
$U(h)^*U(g)=U(h^{-1}g)$. These are strongly continuous
local unitaries. Products of sufficiently small path
increments give the global representation since
subdivision and small homotopy rectangles preserve
the product and the group is simply connected.
Different cones agree by uniqueness of their real
germs on the dense common smaller cone. The vacuum
is fixed and a full spatial turn is fermion parity.

Write $U(R_{-i\beta})=e^{i\beta K_b}$. For an arbitrary
cone list pair the one-angle series of §1 with the
dense finite-orbit vectors using (1). Continue with
conjugation of the angle in the first entry. This
identifies the arbitrary list series at small imaginary
angles with the unitary orbit. Project onto bounded
spectral intervals of $K_b$ and continue, then exhaust
them as in quadrants §1. We get
\[
        e^{-tK_b}[v]=[R_t v]\quad (t\text{ real},\ |t|<r/2),        \tag{3}
\]
with spectral continuation throughout $|\Re t|<r/2$
by the two real margins. This also identifies the
action with the single-field boosts of quadrants.

## 3. Translations and the Weyl rows

Put $S(s,y)=e^{-sH-i y\cdot\mathbf P}$ for $s>0$.
For small real $t$ use (3) on a compact positive
list and its translate, choosing a common cone.
The rotation of the translate gives
\[
 e^{-tK_b}S(s,y)[v]=S(R_t(s,y))e^{-tK_b}[v].
\]
On the right $p=s\cos(\Re t)+y_\parallel\sin(\Re t)>0$
on a narrow vertical strip. The time real part minus
the absolute spatial imaginary part equals
$p e^{-|\Im t|}$. Hence the multiplier and all its
fixed derivatives are locally bounded by the full
cone, giving continuation to $t=-i\beta$. By density
this gives the conjugation law for bounded operators.
In particular the conjugated generators are
\[
     H\mapsto H\cosh\beta-P_\parallel\sinh\beta,\qquad
     P_\parallel\mapsto P_\parallel\cosh\beta-H\sinh\beta ,
\]
with transverse momenta unchanged. Take $y=0$ for
the heat generator and $s\downarrow0$ for spatial
translations. Spectral calculus proves the semidirect
product law for real translations
$e^{i(tH-\mathbf x\cdot\mathbf P)}$. Since the transformed
energy is between $e^{-|\beta|}H$ and $e^{|\beta|}H$
on the joint spectrum, all $D(H^s)$ are invariant.

On rotating an enclosing shell the two vector indices
of the gradient and current cancel. Let $d(t)$ be
the chiral matrix for pulling the action on the
rotated input back through $R_t$, so the transformed
initial current index has coefficients
$d(t)^{-1}_{\alpha\gamma}$. It is the exponential
given by shells (2) with this inverse convention.
Then for small real angles
\[
 \langle Q_\alpha^*[w],e^{-tK_b}[v]\rangle
    =d(t)_{\alpha\gamma}\langle[w],e^{-tK_b} Q_\gamma[v]\rangle .
\]
Choose a common cone for $v$ and the enclosing shell.
The unchanged single shell and disjoint factorization
of covariant §4 justify the equality including internal
collisions. Continue by (3) and use the adjoint core
of fullcone §2. At $t=-i\beta$ this is the operator
identity on compact classes by closedness and duality.
The $H^{1/2}$ core, (2) of fullcone and the transformed
energy bound extend it to that form domain. Spatial
rotations obey the original real law. Consequently
\[
   U(g)Q_\alpha U(g)^{-1}=d(g^{-1})_{\alpha\gamma}Q_\gamma
                              \quad\text{on }D(H^{1/2}),
\]
with the conjugate matrices for Hilbert adjoints.
The Weyl law is unchanged by the common $\sqrt2$
normalization of fullcone.

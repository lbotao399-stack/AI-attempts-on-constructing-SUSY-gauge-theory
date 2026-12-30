# What changes when a crossing is held

Use the variables in [README](README.md), including $V$ for
coarse and $U$ for fine links as in N Part I. This is an example
for an actual unmarked term of the original integration. The
false extension tested here would differentiate a smooth
occurrence sharing arguments with a held factor as if all its
Gaussian coordinates stayed fixed. Neither N nor Rows asserts
that extension.

## 1. A flat observation box in a nonflat odd background

Fix any rank-four period matrix with representatives
$B_{ij}\in\{0,1\}$ for $i<j$. Use coordinates $0,\ldots,n-1$
from the centered-cell cuts of Odd/charts. Write $d_i(x)$ for
the indicator of the last coordinate in axis $i$. In each axis
let $\lambda_i$ vanish throughout an interior interval of
length $n/2$ away from the cut and equal $2/n$ elsewhere.
Take $F_i(z)=\sum_{r<z}\lambda_i(r)$. The cyclic forward
difference is $\lambda_i-d_i$. In a fixed Pauli direction
$K$ of unit norm, $K^2=-1$, take
$$
 \begin{aligned}
 V_j(x)&=\exp(K A_j(x)),\\
 A_j(x)&=\pi\left(\sum_{i<j}B_{ij}F_i(x_i)\lambda_j(x_j)
             -d_j(x_j)\sum_{k>j}B_{jk}F_k(x_k)\right),\\
 \Delta_i A_j-\Delta_j A_i
       &=\pi B_{ij}(\lambda_i\lambda_j-d_i d_j),\qquad i<j .
 \end{aligned}                                                       \tag{1}
$$
The sheet term cancels exactly against the prescribed central
correction. Every corrected chord is at most $4\pi/n^2$.
All links are one in the middle product box. This construction
only needs the periods. No minimal index, saturated denominator
or flat projective quadruple is needed.

Take $n=n_s$ on the original last microscopic step $J=s+1$,
with $s$ large. At fixed $L$ and fixed physical period the
quantity $C_L/n^2$ is $o(t)$ and the box contains the required
hulls, windows and margins. Let $\bar V$ be the copied fine
field, identity inside each cell and the coarse link on
crossings. A face is trivial or the copied face with the
corrected sign by Odd/charts 69–124. All internal tree links
are one for any permitted slice tree. On any fixed predictor
patch gauge the coarse field axially and extend constantly
through fine cells. A strip of bounded area gives logarithms
$O_L(n^{-2})$ there. The minimizing branch is in its analytic
interior and the bond noise chord is $O_L(n^{-2})$ by its
local Lipschitz bound. This uses only small plaquettes in
each patch, with no periodic weak potential.

## 2. A nonzero optional default

Choose an axis-one crossing $e$ from a cell $A$ into $B$
well inside the middle flat box. Take transverse positions
in the cell interior. Let $q$ be the $12$ face starting
at this crossing and $p$ the $13$ face starting there.
Their only shared link is $e$. The other positive crossings
$e_2=e+\hat 2$ and $e_3=e+\hat 3$ project to the same bond.
All three are active non-tree links in the sector with no
seeds. The other two links of each face are internal.
Their tree status will not matter.

Use the actual smooth default $\chi$ of N (10.10). By
continuity fix $1<\gamma<2$ with
$\chi(\gamma^2)=1/2$. Change only $U_{e_2}$ from the
copy to $\exp(\omega K)$, where
$$
            \omega=2\arcsin(\gamma\delta_{\rm fine} t/2).
                                                                    \tag{2}
$$
All face chords incident to $e_2$ equal $\gamma\delta_{\rm fine} t<t$.
Their small factors are all $1/2$, and the factor
$h_q=\chi((r_q/(\delta_{\rm fine} t))^2)-1$ is $-1/2$.
All nonincident face defaults are one after delay. For an intact
all-default example require $W_0>2C_{\rm pred}(L)$ where
$C_{\rm pred}(L)\ge1$ bounds the change of any affected
bond noise chord per unit angle on the weak predictor
patch. This is a finite post-$L$ choice, compatible with
N pp. 116, 130. For example use the maximum of the sum
of the first derivative norms on the finitely many fixed
local orientation stencils on a closed smaller analytic
neighborhood. Then the noise defaults are on plateau,
since $\omega<t$ eventually. Use $c_{\rm chart}>2$ also
meeting the original larger chart margins. The conclusion
about an **intact** all-default term uses these sufficient
margins, with no change to an already selected fit.

Select just this default in the optional list, without
seed products or other hard occurrences. It is an individual
ordinary occurrence before any connected summation, with $q$
here denoting a face, distinct from incoming $q_x$.
N pp. 139–140, 152–153 give its possible regular inputs as the
non-tree edges of $q$. Keep the four-edge stencil, including
identities, on a fixed slice including tags. Hard protectors
are on plateau. If split into rare alternatives, at least one
is nonzero by the exact partition of $h_q$. Adding $p$ as a
**smooth** observation of the response requires no additional
hard inputs. We test the change of variables itself, without
requiring any particular Taylor coefficient on $p$.

## 3. The mask

Vary the coarse field by the gauge transformation with
$G_B=\exp(-\epsilon t'H)$ at the terminal cell, identity
elsewhere, acting by $V_{AB}\mapsto G_AV_{AB}G_B^{-1}$.
Here $H$ is a unit generator orthogonal to $K$. This is
an allowed one-parameter left direction on physical bonds,
of norms at most $t'$, including both orientations.
On all relevant numerical windows the selected affine
source and mean vanish identically by zero curvature
and zero noise residual at the copy and by covariance.
There are no frozen links. The covariance on these arguments
is conjugated by the adjoint rotation at each positive edge's
starting cell. The scalar color blocks at zero follow from
constant $SU(2)$ invariance. The relevant stencils, including
those feeding a window, fit inside the flat box.

At evaluation take $Z=0$ on $p$. With all $Z$ fixed the two
positive crossings move at $t'H$, so the linearized curl on $p$
vanishes. With $q$ held as on N p. 153, the first velocity is
zero, the other $t'H$. Both internal velocities are zero. The
oriented derivative of the logarithm of $p$ is **$-t'H$**.
This loss is first order even though the four displacement
arguments of $p$ are central. We make no plateau assertion
for a larger test containing $e_2$. There is no contradiction
to N Lemma 10.8.

For cell gradient velocities the retained circulation is minus
the removed circulation. It vanishes for all potentials exactly
when the retained incidence is balanced **after** cell
identification, counting repeated edges. Test each cell indicator
and Lie component separately. Matching the two crossing bits
is necessary and sufficient here. See `Cut.lean` for this finite
test. Four distinct independent vertex potentials instead require
all mask bits equal on a simple square.

## 4. The density price through six derivatives

Take the marginal of the non-tree coordinates of $q$. Let
$P$ be the scalar matrix of its precision $C[I,I]^{-1}$ at zero,
$P_2$ the principal two-crossing submatrix and $v=(1,1)^t$.
The entire precision conjugates, including any internal edges
based at $B$. Those internal displacements are zero even after
holding, and both crossings start at $A$. Thus only $P_2$
enters the exponent. For the enlarged marginal also reading $p$,
set all additional unheld arguments to zero. The calculation then
uses the corresponding block of the enlarged inverse, which may
differ from the one for $q$ alone.

On the real slice $\lambda=\beta/y\in[1/2,2]$, set $u=\epsilon t'/g$.
At the fixed physical values above the two held logarithms are
$$
 a_1=-guH,\qquad a_2=\log(\exp(\omega K)\exp(-guH)).
$$
Their scaled values $z=a/g$ give the varying part of the
density relative to held Haar
$$
 D(\epsilon)=\mathrm{const}\,
   \exp\{-\tfrac{\lambda}{2}z^t(P_2\otimes1_3)z\}
          \prod_{i=1}^2 (\sin |a_i|/|a_i|)^{-2}.                     \tag{3}
$$
The determinant is invariant. Conjugation by $K$ reverses $u$,
so every odd jet is zero. At zero $|z|=O(S)$,
$\partial_u z=-vH+O(t)$ and the $k$th derivative for
$2\le k\le6$ costs $O(g^{k-1})$ by analyticity on the fixed
logarithm ball. The even positive Haar log jets are $O(g^2)$.
Consequently the second log jet in $u$ is $-\kappa+O_L(t)$
and the fourth and sixth are $O_L(t)$, where
$\kappa=\lambda v^tP_2 v$ is bounded above and strictly below
uniformly in side by the auxiliary gap bounds. Exponentiating
gives, for $i=1,2,3$,
$$
 \frac{D^{(2i)}(0)}{D(0)}
 = (t'/g)^{2i}\big[(2i-1)!!(-\kappa)^i+O_L(t)\big].                \tag{4}
$$
This uses derivatives in $\epsilon$ on the left. It excludes
a polynomial in $b$ alone as a pointwise bound on these ratios
even for $|z|/S$ bounded. $S$ grows faster than every fixed power
of $b$. The density at this noncentral argument is exponentially
suppressed relative to its central scale. There is no counterexample
to an integrated estimate or to N (12.7).

## 5. A jump if one differentiates a hard default at fixed noise

Use the same background and a **separated** $q_x-1$ of N
(11.1), without any $K$ support. In the first boundary layer
of cell $B$ choose a transverse square in the interior of its
three-dimensional face. Some positive transverse link $W$
of that square is off the tree. Let $x$ be one step back in
axis one from its start. The two parallel positive crossings
$U_0,U_1$ at $x$ and its transverse neighbor go to the ends
of $W$. Put $J_3=HK$, $r=\arcsin(t/\sqrt2)$. At fixed Lie
noise choose displacements $rJ_3$ on the first crossing and
$rK$ on $W$, zero elsewhere locally. Under the same coarse
gauge path
$$
 U_0=e^{rJ_3}e^{\epsilon t'H},\qquad U_1=e^{\epsilon t'H},
 \qquad W=e^{rK}.
$$
The mean remains zero. $K$ here is fixed in the chosen frame.
The fourth link is one. The tested squared chord equals
$$
 2(1-\mathrm{Re}(U_0 W U_1^{-1}))
   =2\sin^2 r\,(1+\sin(2\epsilon t')) .
$$
Indeed conjugating $K$ yields $K\cos(2\epsilon t')+
J_3\sin(2\epsilon t')$. All other faces incident at $x$
have chord at most $2\sin(r/2)<t$, since removing the
pure gauge leaves at most one defect on each. By N §7.3
a flag requires strict excess, so the default minus one
jumps from zero at equality to $-1$ immediately on the
right. This occurs within the broad chart and outside
the central small-noise guard. The original intact fine
defaults would suppress it. The separated summand as
specified on N p. 140 really does test it. Holding all
the arguments together avoids differentiating this jump.
Under the open good convention and null-set exclusion in
A/startup 27–30,42–46 use the two one-sided values $0,-1$.
No identity of the startup density exactly at threshold
is needed.

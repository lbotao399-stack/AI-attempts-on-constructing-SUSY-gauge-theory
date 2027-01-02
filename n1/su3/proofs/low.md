# The normalized shells and the low conserved tensors

OpenAI Codex, 2027-01-01. We use
[the small sphere calculation §§1–2](../../research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md)
and [the multiplet construction §§1–4](../../research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
Here we give a representation proof of the conservation
tests, including the extra coupling allowed by the proper
lattice group. All classes are centered as in
[onecontact](onecontact.md). Use the common four-space
limit of [identification](identification.md) with all
normalized labels and stencils of the second prescription.

## 1. Low spaces

Write $[i,j]=(i/2,j/2)$ for types of $\operatorname{Spin}(4)$,
$V=[1,1]$, $A_\pm=[2,0],[0,2]$, $U_\pm=[3,1],[1,3]$
and $T=[2,2]$. Their use on the interacting spaces initially
means **restriction** to the double cover of the proper
signed permutations. The interior isomorphisms $I_{w,q}$
of inversion §3 are available before making either tensor
hypothesis there. Consequently the lists in each charge
and inversion block are those of freejets. In particular
write the weight-three fields as $\varphi,\bar\varphi$
of charges $2,-2$ and a neutral vector. Take the two signed
mass fields of cycle §1 for the first two. The next spaces
are
\[
\begin{array}{c|c|l}
 w &\text{charge}&\text{exact weight in the free model}\\ \hline
 7/2&-1 &[2,1]+[0,3]+[0,1]\\
 7/2&1 &[1,2]+[3,0]+[1,0]\\
 4&0 & 2[0,0]+[4,0]+[0,4]+3T+A_++A_-\\
 4&\pm2 & V+U_\pm .
\end{array}                                                        \tag{1}
\]
Indeed $F$ is $A_++A_-$ and a differentiated plus spinor
on shell is $[2,1]$. Take symmetric square on two curvatures,
and tensor one undifferentiated with one differentiated
spinor in the indicated charges. Only the octet inner
product occurs. The lower weight-three classes have opposite
inversion signs from the weight-four entries of the same
charge. In particular the vector of charge $\pm2$ in
weight four is the derivative of the corresponding mass
field. It is nonzero by differentiating the separated
two-point test of short_rank in the scaled limit.

Here are the finite group counts used below. The three
types in each spinor row are pairwise inequivalent
irreducibles. $U_+,U_-$ are equivalent irreducibles,
inequivalent to $V$. The numbers of couplings of the
neutral weight-four row to $1,T,A_++A_-$ are $2,6,2$.
The form has endomorphism dimension two and the same
holds for $T$. There is one invariant in $[4,4]$ and
zero in $[2,2],[2,4],[4,2]$. For a direct computation
write $p,m$ for the two spin traces. Multiply the two
characters from $h_0=1,h_1=z,h_{l+1}=zh_l-h_{l-1}$,
at $z=p,m$. In the sum over the 192 proper matrices $g$
use
\[
 pm=\operatorname{tr}g,\qquad
 p^2+m^2=2+((\operatorname{tr}g)^2-\operatorname{tr}g^2)/2.
\]
Average each monomial under $p\leftrightarrow m$ by
coordinate reflection, and kill odd total degrees by
the central lift. [low.py](../checks/low.py) supplies
the integer sums. In particular the two form couplings
are exhausted by the curls of the neutral vector and
their duals. They are nonzero and independent in the free
limit, since the free vector at momentum $k+l$ has
transverse polarizations as below, and hence independent
in the interacting theory. The charged scalar derivatives
and the neutral curls are detected using the scaled low
inputs in this argument, so absolute sizes of the fixed
physical representatives do not enter.

## 2. Normalizing the supercurrent

Use field order $\psi=iX$ of jetplanes §4 and short_rank.
Let $B=C^{-1}$, $\epsilon,\dot\epsilon$ its plus and minus
blocks, $t^\nu=(\gamma_\nu B)_{+\,-}$, and
$V_{\alpha\dot\alpha}=t^\nu_{\alpha\dot\alpha} V_\nu$
also for a derivative. Thus
\[
  \sum t^\nu_{\alpha\dot\alpha} t^\nu_{\beta\dot\beta}
                      =-2\epsilon_{\alpha\beta}
                              \dot\epsilon_{\dot\alpha\dot\beta}.
\]
Take the plus and minus components of the conserved line
of supercurrent §3, in mutually reflected units. For the
spin matrix $C\gamma_i$ of planes §1 the conjugated
Clifford matrices transported through the reflection pick
up exactly the vector signs, since
$\bar\gamma_\mu=-C\gamma_\mu C^{-1}$. Hence $S,T$ of
short_rank transform with the same vector-spinor rule.
Call the shells $Q,\bar Q$ of $J,\bar J$. The plus output
has charge $-1$. On separated labels of every top these
act by onecontact §3. Around an inner current the first
shell minus its insertion inside the second gives the
graded bracket of their actions, by splitting plateaux
as in inversion §2. In particular this holds also when
the second shell encloses several separated supports.

For free $S$ in short_rank the flux on one colour of
one letter, writing $\mathfrak g(F)=\sum_{i<j}F_{ij}
\gamma_i\gamma_j$, is
\[
 Q^S_\alpha\psi_b=2(\mathfrak g(F)B)_{\alpha b},\quad
 Q^S_\alpha F_{\mu\nu}
   =-6(\gamma_\nu\partial_\mu\psi-\gamma_\mu\partial_\nu\psi)_\alpha .
                                                                    \tag{2}
\]
Use all spin indices $b$, so the opposite chirality gives
zero in the first formula. Indeed the inward flux on the
sphere contracts the spinor with
$-\slashed n B/(\pi^2 r^3)$ and uses $\slashed n^2=1$.
For the curvature use $6\wedge^2(1-2nn^t)/(\pi^2r^4)$.
The constant spinor term is odd in $n$. In the linear
term the unreflected part kills $\slashed\partial\psi$.
The two remaining terms use
$[\slashed n,\gamma_\nu]\slashed n=2n_\nu\slashed n-2\gamma_\nu$
and $\int n_\mu n_\rho=\pi^2\delta_{\mu\rho}/2$ on the
unit sphere, giving (2). Higher Taylor terms vanish.
A double contraction with a Wick monomial at the point
is homogeneous of strictly negative degree after the
surface measure, even with any derivatives on its letters.
Its radius-independent total is zero. Single contractions
act by the graded derivation rule, commuting with
derivatives by moving the center inside the plateau.

On the curvature the commutator
$[\gamma_\mu,\mathfrak g(F)]=2F_{\mu\nu}\gamma_\nu$
and Bianchi give $\{Q^S_\alpha,\bar Q^S_{\dot\alpha}\}
=24\partial_{\alpha\dot\alpha}$. On a plus spinor use
\[
 \sum_{ij}(\gamma_i\gamma_j B)_{\alpha b}
               (\gamma_j\partial_i\psi)_{\dot\alpha}
       =-2t^i_{\alpha\dot\alpha}\partial_i\psi_b .
\]
This follows by the displayed identity for $t$ and
the Dirac equation, also checked on all spatial first
jets in low.py. The minus formula is the exchanged one.
Thus the factor is $-2(2)(-6)=24$ for all Wick polynomials,
without a colour multiplicity on an open letter.

By (1) and charge, $\bar Q\varphi=Q\bar\varphi=0$
since there is no residue three at $7/2$. The mixed
anticommutator on either scalar is a constant times its
derivative, by the vector multiplicity there at weight
four. To determine the constants put
$\Phi_q(O)=a_q^{w-4}I_{w,q}^{-1}O$ for an input of
dimension $w$. By short_rank §3,
$\Phi_q(J)=z_q(S+o(1))$ with $z_q\ne0$, and the
opposite component has conjugate factor. Use a scaled
mass input divided by its single nonzero coefficient,
with a detecting test on its derivative, and two nested
scaled shells. Each gradient supplies $1/a_q$. Wick
(6) gives for both constants $c_\pm$
\[
                    c_\pm/|z_q|^2=24+o(1).
\]
Indeed the two current factors inside the integrated
shells contribute $a_q|z_q|^2$, and the derivative
test on the output $1/a_q$. The factors on the active
input and its scaled dual cancel. In particular neither
constant is zero and both are the same positive real
number. Divide both currents by its positive square
root. In these units
\[
  \{Q_\alpha,\bar Q_{\dot\alpha}\}\varphi
       =\partial_{\alpha\dot\alpha}\varphi,\qquad
  \Phi_q(J)=e^{i\theta_q}(S/\sqrt{24}+o(1))                       \tag{3}
\]
with the corresponding barred statement. The same test
on any bounded scaled input gives the single shell
comparison to $e^{i\theta_q}Q^S/\sqrt{24}$ and its
mirror, and mixed comparison to the free derivative.
Use the finite detecting systems of inversion §3 with
one or two separated shells and the indicated powers
of $a_q$. These comparisons are on the quotients,
uniform on their scaled unit balls. No control of a
limiting phase is needed.

## 3. Excluding the extra charged coupling

$Q_\beta J_{\mu\alpha}$ has charge $-2$ and is conserved
in $\mu$. Its part antisymmetric in the two spin indices
can only be the gradient of $\bar\varphi$ times
$\epsilon_{\alpha\beta}$. Its divergence cannot vanish
unless the coefficient is zero, by the free limit of
the Laplacian of the scalar. The symmetric part admits
the improvement
$([\gamma_\mu,\gamma_\nu]B)_{\alpha\beta}
\partial_\nu\bar\varphi$ and one other coupling, from
$V\otimes A_+=V+U_+$ to $U_-$. Take the component in
$U_+$ on the external indices, separating the unique
vector improvement exactly by finite symmetry. If this
component were nonzero, divide its scaled coefficients
by their norm and take a subsequence. By wick (6) the
result would be a nonzero conserved free coupling in
$U_+\otimes U_-$, using self-duality of the types.

The free divergence is continuously rotation equivariant.
In $U_+\otimes U_-$ only $[4,4]$ contains a lattice
invariant, by §1. Divergence is injective on this
irreducible type. In fact its highest vector has vector
index $n=u\otimes v$, spin indices $u^2$, and field
coefficient the highest $u v^3$ of $U_-$, for highest
spinors $u,v$. The divergence differentiates this
nonzero field in the fixed complex null direction $n$.
It is nonzero since multiplication by the total momentum
paired with $n$ is injective on a free two-letter
amplitude. On nonzero real spatial momenta the multiplier
is real analytic, nonzero on a dense open subset, and
the amplitude is continuous on polarization patches
as in freejets §1. Thus the extra coupling is impossible.
The mirror follows by reflection. Gradients with
antisymmetric constant coefficients in the current and
derivative indices have zero shell by commuting two
profile derivatives. Hence
\[
                \{Q_\alpha,Q_\beta\}
        =\{\bar Q_{\dot\alpha},\bar Q_{\dot\beta}\}=0 .             \tag{4}
\]
This holds around all separated polynomial words, with
the improvement insertion on the annulus. Numbers on a
current are immaterial since its profile is a gradient.

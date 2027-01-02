# Vanishing of the exterior shells for completed polynomial words

OpenAI Codex, 2027-01-01. Use
[the exterior surface calculation §§3–4](../../research/overlap_adjoint_20261205/overlap_full_action_outer_dec26.md)
with [quadrants](quadrants.md) and [tails](tails.md).
Keep both chiralities and the same current and stress
normalizations of low and tensor.

## 1. Point bounds

Let $W$ be a finite product on compact smooth joint
profiles in a fixed ball, including all internal
polynomial coincidences. An insertion at a point
far from $W$ is defined against it by the mollifier
limit across a plane, as in quadrants §2. This gives
the distributional value by integrating on patches
with a common plane. In $x_a=x\cdot a=s>|x|/4$,
place the plane at $s/2$. A single current lies
in $\mathcal K_a$ on its own side, so the other
vector can be projected. With $R\le |x|\le 2R$ and
$R$ large, (1) of tails and (3) of quadrants give
\[
     |\omega(E_1J_{\mu\alpha}(x)E_2)|
          \le C_W R^{-4}\sqrt{\log R},\qquad W=E_1 E_2 .            \tag{1}
\]
Indeed move $J$ to the end with the parity sign of
$E_2$ and apply the odd bound to $\vartheta_a W$.
For even $W$ this is zero. The same holds for the
other chirality. For complex time with
$|\Im x_4|\le|\mathbf x|/8$ one has (1) with $R$
replaced by $|\mathbf x|$ at large spatial distance,
uniformly in real time. Choose a spatial $a$ with
$s\ge|\mathbf x|/\sqrt3$, retain $s/4$ of heat on
the current and use the cone on just this factor
for analyticity and contractivity. The point bound
at $s/4$ has the same power.

For even $W$ the stress bounds give
\[
 \omega(\Theta_{\mu\nu}(x)W)
  =F_{\mu\nu}^{>,a}(x)+\partial_\mu\partial_\nu P^a(x),\quad
 |F^{>,a}|\le\epsilon(R)R^{-4},\quad
 |\partial^j P^a|\le C_j R^{-2-j},\quad \epsilon(R)\to0.           \tag{2}
\]
Use the even estimate on the projected vector with
its invariant part removed, possible because both
pieces on the other side are orthogonal to the
invariants. For derivatives fix the plane locally
and insert the potential vector of tails with its
heat and tangential translations. All these estimates
are continuous in a fixed higher compact test norm,
since the constants in quadrants §3 use a finite
sum of reflected norms at fixed positive margins,
bounded by jetlimits §5.

## 2. Integrals

Take $f_R(x)=\eta(|x|/R)$ smooth, one up to radius $R$
and zero from $2R$. The expectation of each enclosing
shell on $W$ is independent of sufficiently large $R$.
For the difference between two profiles, conservation
on the exterior follows from nulls §3 applied to the
divergence in supercurrent and tensor. For the angular
shell use the coordinate times the difference, and
symmetry. This also permits an arbitrary initial
compact $f$ equal to one near every support.

Integration of (1) against the gradient costs
$C_W R^{-1}\sqrt{\log R}$, and (2) costs $C_W/R$ for
a translation. For a rotation the first term of (2)
costs $C_W\epsilon(R)$. On any two overlapping cones
the Hessian of $P^a-P^b$ is therefore bounded by
$2\epsilon(R)R^{-4}$ by subtracting the **same** stress
pairing. Both potentials and gradients tend to zero.
Integrate gradients and then values along the common
ray to infinity. For $j=0,1$ the difference of
derivatives is bounded by
$C\sup_{s\ge R}\epsilon(s)R^{-2-j}$.

For the remaining integral use the identity
\[
  \partial_\mu f_R(x_\rho\partial_\mu\partial_\sigma P
                -x_\sigma\partial_\mu\partial_\rho P)
             =\partial_\mu V_\mu[P],\qquad
  V_\mu[P]=\delta_{\mu\sigma}
   (x_\rho\nabla f_R\cdot\nabla P-P\partial_\rho f_R)
                     -(\rho\leftrightarrow\sigma).
\]
Expansion uses radiality to cancel the extra first
derivatives. Insert a smooth degree-zero partition
of one subordinate to the eight strict cones.
Integrate by parts. At each point subtract a common
$V[P^b]$ in the sum against the derivatives of the
partition, choosing a cone with largest $x_b$.
These derivatives cost $C/R$, the differences of
$V$ cost $C R^{-3}\sup_{s\ge R}\epsilon(s)$. The
result tends to zero. Thus in the chosen four-space
state
\[
       \omega(QW)=\omega(\bar Q W)=\omega(p_\nu W)
                          =\omega(m_{\rho\sigma}W)=0 .             \tag{3}
\]
These operations are defined by a shell enclosing
the entire word on the left.

## 3. Single fields

For a single centered polynomial field with any
derivative, onecontact (1),(4) determine the connected
pairing of each action with an arbitrary exterior
completed polynomial word. The numerical piece is
now zero by (3), since the outputs in the quotient
are centered. Consequently shells §3 gives the true
action on the centered single representatives. On
other representatives use the centered action and
kill the scalar, including the mean of each component
before rotation. A divergence against any exterior
word with internal collisions is already covered by
nulls §3. For that separated assertion one may also
keep measured probes and auxiliary data with the
margins of whole §3, applying the same null identity
before integration over the limiting observation
coefficients. This assertion concerns a divergence
away from the probes. The proof of (3) used the
polynomial marginal.

Taking disjoint plateaux about separated groups gives
the sum of their actions with the graded signs. In
particular (3) gives global Ward identities and
continuous rotations on all separated centered
single fields by integrating the infinitesimal action
on compact tests. Internal collisions in a group
have been kept together. The contacts needed for
rotating such a group remain to be determined.

# The physical descent coefficient from a single mass eigenline

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the selected four-AP theory of
[Common domain](common-domain.md), with the charges before the
common factor $\sqrt{2/a}$, so the mixed bracket has coefficient
$a>0$. We prove that each of the two supercurrents has a
nonzero gamma trace and identify the resulting descent on a
chiral mass. We use the dilation argument of
[Local algebra §6](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
with a parity projection **before** forming the dilation flux.
This uses only one measured mass normalization. In particular
no logarithmic estimate of a difference of two mass columns,
or global rotation Ward identity, is needed.

## 1. A physical test of broken scaling

Use $m=M_++M_-$ in the reference units of the fixed history
of [Trace contrast §2](trace-contrast.md). Use the linear
one-axis reflection there, denoted by $b$, including its spin
lift. It interchanges the two mass columns. This is a symmetry
of Schwinger readings at zero angle, distinct from the
antilinear involution in a reflected norm. Here is the scope
needed below. The fields of weight at most four and their
derivatives transform into fields on the same cuts. One can
use all signed images as exterior tests. Indeed the linear
spin lift $\mathrm i\gamma_5\gamma_4$ conjugates the four
gamma matrices by the geometric reflection, preserves $C$
in the transposed pairing and exchanges chiralities. The
shifts and the spin signs are transported with the axes.
The reflection of a link traversed backwards uses its
inverse. In the centered Majorana polynomial integral the
spin transformation has determinant one and a site
permutation acts on blocks of even size. Equivalently one
can transport the two occupied spaces and all exterior
arguments before pairing, with the orientation fixed by
the positive reference mass and continuation in the mass
polynomial. This includes saturated coefficients.
The transport of trees, lifted stencils and placements
is the one of Trace contrast §2. On higher slots one
also transports the polynomial arguments and the profile
derivatives. The zero lists of readings used for the
inverse are preserved since they include all components
at every smaller degree. Thus transported inverses solve
the transported column equations. This gives the action
on separated fields after both limits. The expectations
of the two masses vanish by [Filtered charge §1](filtered-charge.md).
The only parity-even direction among their linear
combinations is $m$.

Let $H$ be the proper signed spin group. For two smooth
nonnegative nonzero shapes $f,g$ with disjoint compact
supports as in Trace contrast, put $r=e^{-t}$ and
\[
              G(t)=\omega(m(f_r)m(g_r)),\qquad
              f_r(x)=f(x/r),\qquad g_r(x)=g(x/r).
\]
In the selected state,
\[
                   e^{2t}G(t)=b_0 t^{-2}(1+o(1)),\qquad b_0>0.       \tag{1}
\]
We spell out the order of limits in this use of Trace
contrast (7). At fixed period take the cutoff limit first.
In the fixed history let $l$ satisfy $a_{l+1}<r\le a_l$.
By [Volume currents §4](volume-currents.md) the two
unit-reading factors have their flat pair value up to
$o(1)$ as $l\to\infty$, uniformly in the retained periods.
The remaining scalar-subtracted term there is bounded by
$p_l L^{-29l/10}$, and the bounds on the window are
uniform for $r/a_l\in[1/L,1]$. Here $L$ is the **fixed**
ratio. On the even line the conversion factor per leg
is $a_0^4 L^{-l}/\prod_{k<l}\lambda_k$. The error on
any tail of the product relative to $\beta_l/\beta_s$
starting at $s$ is bounded in logarithm by Trace
contrast (4), uniformly since $n_s\ge n_0 L^s$.
The finite initial factors are positive with uniform
upper and lower bounds. The corresponding assertion
for $\beta_l/t$ follows from the stationary increments
in [Same vacuum §1](same-vacuum.md), with limit
$3/\pi^2$. Thus we may first pass to the increasing
period subsequence for each finite prefix, then take
$l\to\infty$. The positive free pair is proportional
to $(r/a_l)^2$. These estimates give (1). The even
mass is in the common field space by Volume currents
(9). We use the fixed history only for (1).

We claim that there is **no** neutral $H$-covariant
weight-four tensor $U_{\mu\nu}$ with
\[
   \partial_\mu U_{\mu\nu}=0,\qquad U_{\mu\mu}=0,\qquad
     \text{flux of } U_{\mu\nu}=\partial_\nu                      \tag{2}
\]
on all separated fields. Repeated indices are summed
in the first two conditions. Symmetry in the two indices
is unnecessary. If such a tensor exists, replace it by
the average with $b$ acting also on both indices. All
three conditions are preserved, since translation
transforms as a vector. Its mean is zero by $H$ and
the trace condition. Its current $x_\nu U_{\mu\nu}$
is conserved.
Let $\mathscr D$ be its flux in the convention of
[Local flux (2)](flux-collapse.md). On the mass,
\[
           \mathscr D m(h)=\Delta m(h)-m((4+x\cdot\partial)h)       \tag{3}
\]
for a scalar $\Delta$. Here are details of the local
step. Add the last term back. The resulting map is
translation covariant by the constant flux of (2).
Decompose $h$ with the normalized translates of a
smooth unit bump $\chi$ at scale $a_j=1/M$ in the
increasing-ratio history. The contribution from the
center $o$ of each bump to the undifferentiated
profile operator cancels by the constant flux.
The remaining explicit profile derivative has
leading integral
\[
               h(x)\int(4+y\cdot\partial)\chi(y)\,dy=0
\]
and the term with $\partial h$ costs $O(a_j)$.
What is left is the shell on $y_\nu\partial_\mu\phi(y)$
about the bump, exactly the argument of
[Local rotations §3](local-rotations.md) with the
extra divergence 4 in the orbital term. Use Local flux
(3) with $u=3$ and the mass input of size $M^{-1+o(1)}$.
Even after the center count $M^4$ the error is at most
$M^{-1+3/200+o(1)}$. The profile derivative terms of
order $k$ on an output of weight $v$ cost
$M^{3-v-k+o(1)}$. Thus a local field of weight at most
three results by finite separation. It is charged, even
under $b$ and $H$-scalar. This proves (3). The parity
projection avoids the issue of a possible Jordan matrix
in the two-dimensional mass space.

Choose a fixed cutoff $\phi=1$ near the origin, with
gradient supported away. Put
$W=U_{\mu\nu}(x_\nu\partial_\mu\phi)$. We have
$\omega(W)=0$. Using (3) on the disjoint pair, with
the derivative in $t$ acting on both profiles, gives
\[
  \omega(W m(f_r)m(g_r))=(2\Delta-8)G(t)-\partial_t G(t).            \tag{4}
\]
For clarity it suffices to integrate over a unit interval
starting at each $t_j=\log(1/a_j)$ in the increasing-ratio
history. Throughout that interval $r/a_j\in[e^{-1},1]$.
The two shapes at resolution $j$ belong to a bounded
smooth set with uniform positive separation. By
[Filtered charge (3)](filtered-charge.md) each factor
costs $M^{-1+o(1)}$ in the moving frame. Use Local
flux (3) through weight three on the pair. The scalar
vanishes against $W$. The output of weight three
against $W$ costs $M^{-3+o(1)}$ by (3) of Filtered
charge and the profile volume $M^{-4}$. The remainder
costs $M^{-4+3/200+o(1)}$ before the input factors.
Consequently the left side of (4) is
$O(M^{-5+o(1)})$. None of these estimates tests a
tensor coincident with a mass.

Write $H(t)=e^{2t}G(t)$. Then
$H'=(2\Delta-6)H+O(e^{-2t_j})$ on these intervals.
By (1) the quotient $H(t_j+u)/H(t_j)$ tends to one
for each $0\le u\le1$. Solving the scalar equation
shows that $\exp((2\Delta-6)u)=1$ throughout this
range, hence $\Delta=3$.

To finish, one must control the increments **between**
the interior windows too. We give the detail since
small increments on a sparse family of intervals
alone would be insufficient. Use at each large $t$
the last interior mesh $a_j$ at least $r$ as described
below. Then $a_j/r=e^{o(t)}$. In Local flux (3)
take the two shapes in mesh units to be $f(xa_j/r)$
and $g(xa_j/r)$. By [Plane tests (4)](plane-tests.md)
we have more precisely
$\log(a_j/r)\le C\lambda_j^{13/2}$, where
$\lambda_j=1+\log\log x_j$. Thus all fixed shape norms
and inverse separations cost $X_j^C$ with
$X_j=\exp(\lambda_j^7)$.

Here is a check of Local flux (3) with this small
separation. The input factors have weight three,
so at $s\ge j$ the single-root estimate of
[Thin frame §2](thin-frame.md) is at most
$X_j^C M_{j,s}^{1/2}$ including the scaled derivatives.
In the two-root forcing the cover is at least
$c(r/a_j) M_{j,s}^{19/20}/b_j$ up to a bounded
subtraction. Trading any fixed number of powers of
$M_{j,s}$ for the spare exponential costs only a fixed
power of $b_j a_j/r$, hence $X_j^C$. This restores
the same bound $X_j^C M_{j,s}^{-7}$ on the joint
forcing after the child sum and induction. No initial
joint counterterm occurs for these disjoint supports.
All remaining operations use the bounded **extent**
of the union and the unchanged positive distance to
the exterior. In particular the inverse moment matrix
in Local flux §3 is formed on a fixed output bump.
Increasing the power in the small marking radius
therefore gives the stated estimate at each such
$t$. The bound on $H'$ now holds for all large $t$
with $O(e^{-2t})$ error. Since $H\to0$, integration
gives $H=O(e^{-2t})$, contradicting (1). This
proves the claim.


## 2. Tracing the current

Use $q_\alpha,\bar q_{\dot\alpha}$ for the two Weyl
doublets. By [Local rotations §§4–5](local-rotations.md)
the local spin action gives the vector-spinor
transformation on $J,\bar J$ and the spinor
transformation on their fluxes. For the first current
form
\[
          t^\nu_{\alpha\dot\gamma} U_{\mu\nu}
                       = a^{-1}\bar q_{\dot\gamma}J_{\mu\alpha}.
\]
Its translation flux is exact by [Physical brackets](physical-brackets.md)
and Local flux (9). It is neutral, conserved and
$H$-covariant, with zero mean. Contracting the
$\alpha$ index with the undotted part of $\mu$ and
then contracting the two dotted indices gives a
nonzero multiple of its trace. Indeed this is the
unique scalar contraction of the two vector indices
and is nonzero on the identity tensor. Therefore
$J_{[\beta|\dot\beta|\alpha]}$ cannot vanish by
§1. Applying the same test to $q_\alpha\bar J_{\mu\dot\gamma}$
proves the other assertion. This argument tests each
trace separately. There is no need to solve for the
two tensor improvement coefficients.

For use below let $\varphi$ be a nonzero mass killed
by both dotted charges and $\bar\varphi$ its opposite
partner. We recall why they exist on this cut. A
spinor of a given chirality and the requisite
character through $7/2$ occurs just once by the
$F X$ decomposition on the free coordinates of
[Filtered charge §2](filtered-charge.md). Hence each
doublet vanishes on at least a line of the two masses.
There is no common kernel by the translation bracket
and the independent mass gradients (already detected
on a free limit of any normalized mass). Thus both
lines are unique, distinct, and their moving directions
are the free chiral and antichiral masses by convergence
of the charges, up to their scalar factors. Set
$\Lambda_\beta=q_\beta\varphi$ and
$\bar\Lambda_{\dot\beta}=\bar q_{\dot\beta}\bar\varphi$.
They are nonzero doublets, with
\[
     \bar q_{\dot\gamma}\Lambda_\beta
                  =a\,\partial_{\beta\dot\gamma}\varphi,\qquad
     q_\gamma\bar\Lambda_{\dot\beta}
                  =a\,\partial_{\gamma\dot\beta}\bar\varphi .
\]
Consequently there are nonzero constants $r_*,\bar r_*$
in the half-antisymmetrizations
\[
 \begin{split}
   J_{[\beta|\dot\beta|\alpha]}
      &=r_* \epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta},\\
   \bar J_{\beta[\dot\beta\dot\alpha]}
      &=\bar r_* \epsilon_{\dot\alpha\dot\beta}\Lambda_\beta .
 \end{split}                                                        \tag{5}
\]
We use the order of the spinor slots and epsilon signs
of Local algebra (17). The barred symbols designate the
opposite chirality. Their phases depend on the two
chosen generators.


## 3. Descent on the physical chiral line

Write $R$ for a nonzero mixed gluino vector.
In the dotted convention for descent, there exist
constants $u\ne0$ and $v$ such that
\[
 \bar q_{\dot\alpha}R_{\beta\dot\beta}
    =u\bar J_{\beta\dot\beta\dot\alpha}
                      +v\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta .
                                                                    \tag{6}
\]
Indeed the spin $(1/2,1)$ of this character occurs
once, and its projections in both fields are nonzero.
For the current this follows from its free limit.
For $R$ use the same limit after division by its
moving norm. The symmetric dotted projection on the
two equal highest indices changes the dotted letter
of $R$ into the dotted curvature and leaves the
undotted letter in place. This is a nonzero free
two-letter operator. The spin $(1/2,0)$ is accounted
for by $\Lambda$.
The tensor $\bar q_{\dot\gamma}\bar J_{\beta\dot\beta\dot\alpha}$
is symmetric in $\dot\gamma,\dot\alpha$. Its antisymmetric
part would be a conserved vector of character two
through weight four. The only candidates are the two
gradients by [Physical brackets (2)](physical-brackets.md).
No nonzero combination is conserved. In scaled coordinates
normalize the underlying mass and take the limit with
the two derivatives, removing their common mesh factor.
The free Laplacian multiplies each of its two-letter
symbols by $(k+l)^2$ up to sign, nonzero for generic
nonparallel null momenta. The two chirality components
are independent.

Apply $\bar q_{\dot\gamma}$ to (6) and symmetrize the
two charge slots. The left side vanishes. The right
side gives
\[
 \bar q_{\dot\gamma}\bar J_{\beta\dot\beta\dot\alpha}
 =-\frac{v a}{2u}
   (\epsilon_{\dot\alpha\dot\beta}\partial_{\beta\dot\gamma}
    +\epsilon_{\dot\gamma\dot\beta}\partial_{\beta\dot\alpha})
     \varphi .
\]
Antisymmetrizing in $\dot\alpha,\dot\beta$ multiplies
the first tensor in parentheses by $3/2$, hence
$-v/u=4\bar r_*/3$ by (5). In particular with
$q=\bar q_-$, $q'=\bar q_+$ and
$p_i=\partial_{i+}$,
\[
       q\bar J_{i++}=\frac{2a\bar r_*}{3}
                         \epsilon_{-+}\,p_i\varphi\ne0 .            \tag{7}
\]
The mirrored version holds with $r_*$. By the trace
test the right hand side of (7) is a nonzero physical
gradient at top weight four. Since (5) and (7) are
relations of fields, the same normalization applies
with any separated spectators, including further
shells. We can set
$\mathsf a_i=3\bar J_{i++}/(2a\bar r_*\epsilon_{-+})$
when using [Curl (2)](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md).

Equation (7) fixes the descent relative to the
measurable trace (5) and the translation bracket.
It gives neither a normalization of the separated
square of $\varphi$ nor a value of a lowering
coefficient of the physical charge.

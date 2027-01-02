# Local bracket on one simple ideal

## The extra order-four possibility

Use the intermediate currents and the local shell operations in
[the line calculation](line.md). Write $\varphi,\bar\varphi$
for the two charged scalar directions annihilated respectively by
$\bar Q,Q$. For $2h^\vee>4$ they are the two mass directions by
the missing residues in weight $7/2$. At order four there is
one spinor of the required type for each output, so on the
two-dimensional scalar plane each operation has a kernel of
dimension at least one. The kernels have zero intersection by
the mixed derivative identity and injectivity of the derivative.
They are exchanged by reflection. Their scaled limits on unit
vectors are the plus and minus squares respectively, since (2)
of [the free action](line.md) kills just those lines for the
opposite actions. Use throughout the physical mass units of
[the pair transport](tangent.md), changing the basis of the
plane for this calculation only.

Here is the scaled comparison used below. A fixed finite
choice of separated smooth profiles and exteriors detects
the free quotient at any specified output weight. In the
scaled coordinates of [the current proof](line.md) its
matrix on the complement converges to that invertible
matrix. The value of a shell on one scaled input is obtained
on the same tests with one extra separated annulus.
Use a translated and scaled plateau for each test, and
the one extra variation of the profile in the case of (1)
there. Its derivative costs $1/a_q$ and a coordinate
multiplier on the centered configuration costs $a_q$.
Thus on bounded sets of scaled inputs, after the powers of
$a_q$ in the output identification, $Q$ acts up to $o(1)$
as $e^{i\theta_q} Q^S/\sqrt{8l}$, with the opposite
phase for the other chirality. The phase is $z_q/|z_q|$
in that proof. The same assertion holds for nested shells
and for the translation and angular shells of any tensor
converging in the scaled coordinates. It follows by solving
the finite detecting systems, with no bound on the inverse
change to fixed coordinates. Multiplication of a scaled
input by a diverging factor is allowed only after division
by its actual norm in this test.

Consider $Q_\beta J_{\mu\alpha}$, conserved in $\mu$.
Its alternating spin part could only be a gradient of a
charged scalar times $\epsilon_{\alpha\beta}$. The Laplacian
is injective there by the scaled free test on the two
squares, so this part vanishes. In its symmetric part the
vector copies are improvements, with
$([\gamma_\mu,\gamma_\nu]C^{-1})_{\alpha\beta}$ on the
derivative of a charged scalar. Subtract these. The other
possible couplings are from $[3,1]$ to $[1,3]$, and only
at order four also to $[3,1]$. Each has dimension one for
the proper signed group by the [character sums](../checks/shell_action.py).
Suppose the remainder were nonzero. Divide by its scaled
norm and take a subsequential free limit. The first
coupling has continuous type $[4,4]$ since the other three
types $[2,2],[2,4],[4,2]$ have no finite invariant.
Its highest component has vector direction $n=u\otimes v$
for two highest spinors and field component of highest
weight. The divergence multiplies this nonzero free field
by the total momentum paired with $n$. The multiplier
is nonzero on a dense open set of the two independent
momenta, so divergence is injective on that irreducible
type. Its image cannot cancel the continuous scalar
coupling from $[3,1]$ to itself.

For the last coupling we supply the additional test needed
when the scalar characters agree. In the two-dimensional
spin frames let
$$
 \Phi_{\gamma\dot\delta;\alpha\beta}
   =:\psi_{(\gamma}\cdot
      \partial_{\alpha|\dot\delta|}\psi_{\beta)}: .
$$
Here the colon denotes free Wick order and the parentheses
average over the six permutations of the three plus
positions. Recover the vector by contraction with
$\overline{t^\mu}/2$ in these frames. This is the
unique continuous scalar coupling just described.
By direct contraction its flux with $\alpha=\beta=1$
on the third spinor component has coefficient $2i$
on $\partial_1\psi_1$ after solving for the time jet.
For detail, put $z_{\lambda k}=\partial_\lambda\psi_k$
in the orthonormal coordinate frame, with
$z_4=-\gamma_4\sum_{\substack{i<4\\\mathrm{spatial\ axes}}}
\gamma_i z_i$. For each permutation $(k,i,j)$ of
$(\gamma,\alpha,\beta)$ sum over $\mu,\nu,\gamma,\dot\delta$
in the vector and spin frames the factor
$\overline{t^\mu_{\gamma\dot\delta}}t^\nu_{i\dot\delta}/72$
times
$$
 \sum_{\substack{\lambda\\\mathrm{axes}}}
 (\delta_{\mu\lambda}t^\nu_{j\dot h}
 -2\delta_{\mu\nu}t^\lambda_{j\dot h}
 -2\delta_{\nu\lambda}t^\mu_{j\dot h})z_{\lambda k}
 -3 t^\mu_{k\dot h} z_{\nu j}.
$$
This uses the fourth moment $\pi^2/12$ times the three
delta pairings on the unit sphere. The last contribution
has the sign of contracting through an odd derivative.
On $z_{11}=1$ and the other spatial entries zero the two
sums before division by 72 are $144i$ and zero for the
third and fourth spinors [respectively](../checks/shell_action.py).
Hence on the minus square the flux has a nonzero
$\partial_1\psi_1\cdot\psi_4$ entry. The bracket of
two $Q$ on $\bar\varphi$ is exactly zero since
$Q\bar\varphi=0$. The removed curls have zero flux.
This contradicts the free limit for a nonzero remaining
coupling. This calculation supplies the order-four
test independently of its [earlier use](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
Reflection gives the opposite conclusion on the conjugate
blocks. Thus the equal-chirality local brackets vanish
on every separated input.

## The two mixed currents

Use the following algebra of [the two improvements](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/tensor.md)
and [the stress variation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/shells.md).
We give the hypotheses and the coefficients here because
the colour metric and the axial order both vary.
The neutral part of exact weight four has types
$$
 2[0,0]+[4,0]+[0,4]+3[2,2]+[2,0]+[0,2].
$$
Indeed take the symmetric curvature square and one
differentiated spinor with an undifferentiated one,
of opposite chirality. The neutral vector at weight
three has opposite inversion. There are $2,6,2$
couplings to scalars, traceless symmetric tensors
and two-forms. The last two are precisely the curl
and dual curl of the axial vector, independent by the
free limit. Denote that vector by $R$, with scale
fixed below. Use the improvements
$$
 C^1_{\mu\nu}=\partial_\nu R_\mu-\delta_{\mu\nu}\partial\cdot R,
 \qquad
 C^3_{\mu\nu}=\sum_{\substack{i,j\\\mathrm{axes}}}
                  \varepsilon_{\mu\nu ij}\partial_i R_j ,
 \qquad\varepsilon_{1234}=1.
$$
Their first divergences vanish identically, also
as insertions with derivatives on the external tests.
Write $T,\widetilde T$ for the vector coefficients
of $\bar Q_{\dot\alpha}J_{\mu\alpha}$ and
$Q_\alpha\bar J_{\mu\dot\alpha}$ respectively, in
the $t^\nu$ basis. Remove their antisymmetric parts
uniquely by the two improvements.

Their symmetric tensors agree. To verify the needed
free test, the three traceless types have representatives
given by the traceless Maxwell square, the symmetric
spin kinetic tensor and the traceless symmetrized
derivative of the axial vector. The first two are
conserved. The divergence of the third is half the
Laplacian of that vector by the free Dirac equation,
nonzero by the same total-momentum test. Neither of
the two scalar curvature gradients cancels it, and
they are independent of each other. On each traceless
type the extra signed invariant belongs to $[4,4]$.
On their sum the highest tensors have both vector
indices $n$ multiplying the $n,n$ component of the
three fields. The three highest components are
independent by their field contents and conservation.
Thus the same momentum argument excludes the entire
extra space. This leaves two free conserved tensors.
Their fluxes act separately on the spin and curvature
letters. The scaled limit of the mixed shells gives
the derivative on **both** letters by (2) of
[the line proof](line.md), since the phases cancel.
The improvement coefficients in scaled units converge
by independence of the two free curls. Thus both
separate actions are nonzero. A nonzero difference
of the two symmetric tensors, divided by its scaled
norm, would give a free conserved tensor with zero
flux, first on the mass and then on the curvature-spin
field. The first kills its spin coefficient and the
second its curvature coefficient. Denote the common
tensor by $\Theta$, choosing an exactly symmetric
representative. It tends to the sum of the two
translation-normalized free tensors.

Set $\Lambda=Q\varphi,\ \bar\Lambda=\bar Q\bar\varphi$.
Use $F,\bar F$ without vector indices in this calculation
for the two descendants determined by
$Q_\alpha\Lambda_\beta=\epsilon_{\alpha\beta} F/2$ and
its mirror. Write $r,\bar r$ for the antisymmetric
spin coefficients of $J,\bar J$ on
$\epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta}$ and
$\dot\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta$.
The one-copy spin multiplicities and the nonzero
free symmetric component of $Q R$ permit fixing $R$
so its coefficient on $J$ is one. The complete result is
$$
\begin{aligned}
 Q_\alpha R_{\beta\dot\beta}
 &=J_{\beta\dot\beta\alpha}
       -\tfrac43 r\epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta},\\
 \bar Q_{\dot\alpha}R_{\beta\dot\beta}
 &=-\bar J_{\beta\dot\beta\dot\alpha}
       +\tfrac43\bar r\dot\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta,\\
 T&=\Theta+C^1/2+C^3/4,\qquad
 \widetilde T=\Theta-C^1/2+C^3/4,\\
 \operatorname{tr}\Theta+\tfrac32\partial\cdot R&=-\bar r F,
 \qquad \operatorname{tr}\Theta-\tfrac32\partial\cdot R=-r\bar F,\\
 Q_\gamma J_{\beta\dot\beta\alpha}
 &=\tfrac{2r}3(\epsilon_{\alpha\beta}\partial_{\gamma\dot\beta}
             +\epsilon_{\gamma\beta}\partial_{\alpha\dot\beta})
                    \bar\varphi .
\end{aligned}                                                       \tag{1}
$$
Here vector indices converted to a spin pair use $t$.
For clarity, the same-chirality improvement could
initially contain *both* scalar gradients at order
four. Applying $Q$ to the first line with an unknown
coefficient $k$ instead of $-4r/3$ and symmetrizing
the two $Q$ indices fixes it to the last line with
coefficient $-k/2$. Its alternating projection in
the current spin and first vector spin gives
$r=-3k/4$. No identification by charge of the two
scalars was used.

To reproduce the other coefficients in (1) let $c'$ denote
the unknown coefficient of $\bar J$ and let
$y_1,y_3,\tilde y_1,\tilde y_3$ multiply the two
improvements in each mixed current. The traceless
symmetric part of the bracket on $R$ at the free
limit forces $1+c'=0$ by the Maxwell content.
The antisymmetric part gives
$y_1-\tilde y_1=1,\ y_3=\tilde y_3$. The two alternating
spin projections of $T,\widetilde T$ have only a
scalar by the definition of $r,\bar r$. Their
two-form equations are
$-y_1/2+y_3=-\tilde y_1/2-\tilde y_3=0$.
Their scalar equations are the two traces of (1).
The reflected $k$ equation has the additional
minus from $c'=-1$. The trace contribution in
the bracket on $R$ is then
$-(\bar r F-r\bar F)\delta_{\mu\nu}/3
=\delta_{\mu\nu}\partial\cdot R$.
Thus $p_\nu R_\mu=\partial_\nu R_\mu$ exactly.
All these calculations are modulo the common
numbers, prior to choosing the vacuum.

## The angular tests

Write $S_{\mu\nu}=[\gamma_\mu,\gamma_\nu]/4$
on spinors and let $p'=p-\partial$. The two
trace equations first give $p'(r\bar\Lambda)=0$
and its mirror. Explicitly put $L=r\bar\Lambda$ and
define $(\slashed\partial L)_\alpha$ by
$\partial_{\alpha\dot\beta}L_{\dot\gamma}
-\partial_{\alpha\dot\gamma}L_{\dot\beta}
=\dot\epsilon_{\dot\beta\dot\gamma}(\slashed\partial L)_\alpha$.
Then $Q_\alpha(r\bar F)=3\partial\cdot(Q_\alpha R)
=2(\slashed\partial L)_\alpha$. Apply the mixed bracket
to $L$ to obtain $p_{\alpha\dot\beta}L_{\dot\gamma}
=\partial_{\alpha\dot\beta}L_{\dot\gamma}$.
By Jacobi $[p'_{\alpha\dot\beta},Q_\gamma]$
is alternating in $\alpha,\gamma$. Apply it to
$R_{\delta\dot\delta}$, using $p'R=p'L=0$.
The result $p'_{\alpha\dot\beta}J_{\delta\dot\delta\gamma}$
is alternating in $\alpha,\gamma$ and symmetric
in $\delta,\gamma$. These transpositions have
inconsistent signs under the braid relation, so
it vanishes. Hence $p'J=p'\bar J=0$.

In $Q_\gamma\bar Q_{\dot\beta}J_{\mu\alpha}$
use this last identity, the last line of (1), and
subtract the variation of both improvements. This gives
$$
 Q_\gamma\Theta_{\mu\nu}
   =-\tfrac12\sum_{\substack{j\\\mathrm{axes}}}
      (S_{\mu j}\partial_j J_\nu+
       S_{\nu j}\partial_j J_\mu)_\gamma .                          \tag{2}
$$
The [entry elimination](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/shells.md)
uses just the inverse $\overline{t^\mu}/2$, the
alternating spin projection of $\partial_jJ$ and
its one vector divergence. [An integer check](../checks/improvements.py)
below uses the same Clifford matrices as the bare
coefficient computation. The mirror transposes $t$,
exchanges alternating blocks and reverses the relative
dual sign. There is no division by a trace coefficient.

Integrating (2) on the two terms of the angular
shell, the Hessian contracted with $S_{\mu j}$
vanishes. For the other Hessian use current
conservation on the annulus with test
$x_\rho\partial_j f$. The remaining terms give
$[Q,m_{\rho\sigma}]=-S_{\rho\sigma}Q$
and the reflected formula, as in
[the first angular test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/shells.md).
On the two scalar directions the intrinsic action
in (1) of [the shell formula](line.md) vanishes
by the absence of an invariant two-form. On $R$
its scaled change is scalar, so the matrix equals
its free limit. Here is a check of that limit.
For a free letter the angular action of the limiting
stress differs from the orbital action by a constant
matrix, by homogeneity of the single contraction.
The difference from the expected spin matrix
satisfies $B K(n)+K(n)B^T=0$ in a two-point test
at each direction, with $K$ the letter kernel.
Indeed the large free stress shell on this test
vanishes by two contractions, each costing at
least radius to the power $-3$. Thus $B$ commutes
with all $K(n)K(n')^{-1}$, the rotations generated
by two reflections. Its blocks are scalar on the two
inequivalent irreducibles, but a two-form has no
scalar image by continuous free covariance. This
proves the angular law for each letter and then
for derivatives and Wick polynomials. The two
contractions on one vertex still have negative
degree with the extra coordinate.

Now the bracket with $Q,\bar Q$ gives the ordinary
intrinsic action on $\Lambda,\bar\Lambda$, then
on both currents by (1), then on $\Theta$ by
the mixed action and the two improvements.
This proves the ordinary local tensor law on
the tensor itself. Everything through (2) and this
test holds on a coordinate ball at fixed side,
as well as in the four-space hierarchy.

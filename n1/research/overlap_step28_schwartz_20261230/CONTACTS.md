# The axial Ward identity at coincident points

[Guide](README.md) · [Centered equations](CENTERED.md) · [Chiral pair matrices](PLAQUETTES.md) · [Construction](CONSTRUCTION.md) · [Fine links](REDUCTION.md) · [Proof audit](VERIFY.md)

At finite cutoff one has to distinguish multiplying the individually
centered fields from performing all auxiliary contractions on their
product. The distinction can be measured in a two-point function of
the actual article, even before choosing a sequence of couplings.

## A finite test that distinguishes the two prescriptions

Use distinct directions $i,k$, spacing $a>0$ and the identity mixing
matrix. Insert the two fields
$\ell=(F_{ik}\lambda_0,F_{ik}\lambda_1)$ with the exact Pauli
normalization, spin numbering and four antiperiodic seams of
[Paper.Target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Target.lean).
Write $p_x$ for the article's position of site $x$.
One smooth cutoff $c$ and one positive integer $B$ work simultaneously
for every $N=2BM$ with $M\ge1$, every real $\beta$ and every function
$f$ of two points. The literal reading is

\[
  \texttt{latticeCorrelation}(a,\beta,c,1,\ell,f)
    = a^8\sum_x f(p_x,p_x)\,d_{ik}(x),\qquad
           0<d_{ik}(x)\le 10^{-6}.
\]

The contact completion specified below gives **zero** on the same
input. These are
[`diagonal_formula`, `literal_positive` and `distinct_extensions`](ChargeLimit/ContactDiagonal.lean),
[`measured_pos` and `measured_le`](ChargeLimit/ContactCoincident.lean)
and [`completed_zero`](ChargeLimit/ContactDoublet.lean).
All statements besides existence of the window also work for a given
`IsCutoff` and `IndexWindow`. A nonnegative test positive at any one
sampled diagonal point detects the difference. The witness $f=1$ in
`distinct_extensions` is allowed in the finite sum. It is not a
strictly ordered test. For the latter all diagonal evaluations are
zero and the two prescriptions agree in **every** channel.

[The distributional calculation](DIAGONAL.md) proves that the
coefficient is constant on the torus and identifies the strong
limit, whenever it exists, for scalar mixing.

### What the coefficient measures

Let $g$ be the forward fine plaquette based at `fineSite` $x$ in
directions $i,k$. For $U$ a full fine configuration put

\[
  E(g) = \sum_b F_{ik}^b(x)^2
       = 1-(\operatorname{Re}g_{00})^2,\qquad
  w(U)= W_{\beta,c}(U)
    \operatorname{Re}\frac{\operatorname{Pf}(C D(U))}
                             {\operatorname{Pf}(C)} .
\]

Here $C$ is the full spin charge matrix, $D$ is the massless overlap
on the coarse links, and $W$ includes the cutoff. Then
$d_{ik}(x)=\int E(g)w\,dU/\int w\,dU$, with product Haar measure.
The ratio uses the **integrated** vacuum. The formula follows from
the fixed-link contraction, with no division by a gauge-dependent
Pfaffian. For the upper pair at one site that contraction is
$\delta_{ab}$ times the unnormalized vacuum, including where the
vacuum is zero. See [`axial_pair` and `upper_pair`](ChargeLimit/ContactPair.lean).
Squaring the three Pauli coefficients and using the quaternionic
coordinates gives [`energy_formula`](ChargeLimit/ContactPlaquette.lean).
The bound $E(g)\le\|g-1\|^2$ and the actual support condition supply
the uniform upper estimate.

The real density $w$ is [nonnegative](ChargeLimit/ContactDensity.lean)
and [continuous](ChargeLimit/ContactPositive.lean). The proof glues
the expression on the closed regular set to zero on the closed
zero-weight set. Their union covers the gauge space. The density is
positive at the trivial field by the antiperiodic free estimate.
Although $E(1)=0$, moving one fine link through
$\cos t+i\sigma_0\sin t$ changes the tested holonomy from $1$
to this matrix. Its energy is $\sin^2 t$. The opposite edge is a
distinct link even on a fine lattice of side two. Every neighborhood
of the trivial field therefore contains a point with $E>0$. Continuity
and full support of Haar measure give strict integral positivity.
See [the path proof](ChargeLimit/ContactPath.lean). This path proof gives qualitative positivity.
[The thermal argument](LOCALCOST.md) additionally gives the exact
order $1/\beta$ when $\log\beta/N^4$ is bounded and $N\ge2$.

## The entire contraction map

Use the order of the article's generators and its **right** exterior
derivative $\partial_r$. [`average`](ChargeLimit/ContactAverage.lean)
is $\kappa^{-1}\operatorname{flip}\circ\texttt{rawAverage}$,
where $\kappa\ne0$ is the auxiliary vacuum. The flip is forced by
the left test in `Paper.partial_spec`. To check this sign, put
an arbitrary polynomial $B$ to the right of the shifted observable
$A(\lambda+\xi)$. Move the last auxiliary generator past $B$,
then integrate by parts. The flip in the right Leibniz rule cancels
the crossing sign. Testing against every $B$ and using nondegeneracy
gives a polynomial equality. This works in odd degree and with
arbitrary repetitions. The physical quadratic matrix can be singular.

[The recursion](ChargeLimit/ContactRule.lean) specifying the linear
maps $W_t$ on the whole Grassmann algebra is

\[
 W_t(1)=1,\qquad W_t(A\lambda_p)=W_t(A)\lambda_p+
                \sum_r t C_{pr}W_t(\partial_r A).
\]

At $t=1$ this is the normalized average above. We prove uniqueness
by [induction retaining all lower derivatives](ChargeLimit/ContactInduction.lean),
commutation with every derivative by anticommutation, and existence
for any complex $t$ by [diagonal rescaling](ChargeLimit/ContactChange.lean).
Consequently
$W_s W_t=W_{s+t}$, $W_0=1$ as a map, and $W_t^{-1}=W_{-t}$.
[`wick_pair`](ChargeLimit/ContactGroup.lean) gives the contact
$t C_{qp}$ for the ordered pair $\lambda_p\lambda_q$. Reversing the
indices would change the sign.

The product
$X\star_t Y=W_t(W_{-t}X\,W_{-t}Y)$ is associative with unit.
[`complete_fold`](ChargeLimit/ContactProduct.lean) shows that
contracting the full bare word once equals iterating $\star_1$ on
the literal mixed lattice fields, which already contain the
bilinear subtraction of six. Thus insertions may be split into
arbitrary consecutive subwords and recombined even when their sites
overlap. [`words_integrable`](ChargeLimit/ContactSmooth.lean)
proves integrability of both word prescriptions at every order.
Away from coincidences the product reduces to literal multiplication
by the earlier [disjoint-word theorem](ChargeLimit/GaussianWords.lean).

## The anomalous change of variables

Let $J$ multiply each generator by $i$ or $-i$ according to chirality.
The charge matrix couples only equal chiralities, so $J W_t=W_{-t}J$.
On literal observables the action is
$R=W_1 J W_{-1}=W_2 J$. Its square is fermionic parity and its fourth
power is the identity. For **every** polynomial $A$ and regular
coarse gauge field $V$, the massless Berezin reading $L_V$ obeys

\[
 L_V(R A)=\exp(i\pi\,\mathrm{index}(V)/2)\,L_V(A).
\]

[The proof](ChargeLimit/ContactAnomaly.lean) uses
`Paper.fiber_rotation`. The window makes the phase one wherever the
Wilson weight is nonzero. [`hierarchy_invariant` and `selection`](ChargeLimit/ContactHierarchy.lean)
then give covariance of the completed hierarchy under rotation of
the input columns of *any* mixing matrix, and vanishing for a
nontrivial product of eigenphases. The all-site action $R$ includes
the contraction correction. Simply multiplying the phases on the
literal product would contradict the strict example above.

## Scope and inputs

These are finite theorems on the massless adjoint-overlap route. They
do not identify the completed words with a particular renormalized
contact prescription in the limit, or assert reflection positivity
of sharp overlap at finite spacing. In particular convergence on
strict tests alone cannot determine a choice of contact terms.

The normalization, orientation, auxiliary change of variables and
one-bilinear result are from the pinned article, especially
[Average](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Average.lean)
and [Bilinear](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Bilinear.lean).
Compare the parallel [occupied-source handoff by Renko6626 and Native Dot Astra](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8bad10f3eb5d2bd1acca2e439d28ef5f294a7008/n1/research/overlap_actual_source_20261231),
which documents separated centered products and distinguishes repeated
contacts. The calculations above use the article and this packet's
earlier disjoint-site proofs directly.

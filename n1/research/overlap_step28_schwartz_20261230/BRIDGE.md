# From one current insertion to physical supersymmetry

[Guide](README.md) · [Gram input](GRAM.md) · [Euclidean Ward identities](GAPS.md) · [Closed variations](OPERATORS.md) · [Physical limits](PROOF.md)

## The implication

[`Bridge.Counted.construct`](ChargeLimit/BridgeCounted.lean) concludes
`Paper.SuperYangMills`. Its companion `Counted.charged` gives the
bounded interacting law of sectors with the common triple $(z,y,w)$.
These are **conditional** results. Here is the proposed use of the
theorem at the interface of Steps 19 and 28.

* Use a [word input](ChargeLimit/WordTests.lean) with Gram entries $G$,
  positive shifts $S$, empty word and compact spatial insertion
  matrices. Use the same canonical signed regulators, separated
  product checks, interior charts and lattice short-distance tests
  as in `GramChecks`.
* Supply the calculus of Euclidean variations $q$ and their reflected
  pairings on the finite word space $D$. [The measured argument](GAPS.md)
  is one way to obtain the pairings and the required spectrum.
* Replace the full `WardLimits` input of `GramChecks` by the three
  lists below. There is no separate hypothesis on a physical vacuum
  trace, a two-current transformation of a field, or a limiting charge
  with any property whatsoever.

The countability assertion concerns these calibration tests. For
instance it does not assert that the sharp insertion estimates at
arbitrary positive times have been checked by sampling. The comparison
in item 3 is a substantive hypothesis. Knowing all the Ward readings
away from collisions does not by itself identify a current at the
physical boundary.

## Exact calibration tests

Use a countable compact family $B$ dense at each support radius,
as in [the Ward tests](WARD.md). Fix a list $r_k$ of finite Euclidean
word sums. Require [`Total`](ChargeLimit/BridgeProbes.lean), i.e. for
each $x\in D$ and $\epsilon>0$ some $k$ satisfies
$\operatorname{Re}G(x-r_k,x-r_k)<\epsilon^2$.

1. [`First`](ChargeLimit/BridgeElementary.lean) requires $w\ne0$ and
   the regulated tests of the **divergence** and **one action on a
   bilinear**, with this same triple, on the countable compact codes.
   The predicate `Elementary` explicitly excludes both double actions.
   In particular the proof of conservation does not appeal to a
   previously constructed physical charge.
2. [`SpinList`](ChargeLimit/BridgeRays.lean) tests
   $G(Hr_k,S(1,0)Fr_k)=0$ with $(F,H)$ the two reflected actions
   in component 0, in component 1, and their componentwise sum.
   These three diagonal identities are equivalent to vanishing of the
   homogeneous brackets modulo the radical. With the additional
   [spin turn](ChargeLimit/CoreRotation.lean) the first one suffices.
   This step uses boundedness of the heated **square**, so that
   density in the ordinary Gram norm works.
3. [`ListTest`](ChargeLimit/BridgeList.lean) compares **one** finite
   physical current with **one** formal Euclidean action. For each
   integer $n$ use all finite words $\ell$ with letters from $B$ at
   radius $n$, including the empty word. For each chirality and spinor
   index write $F$ for its action and $H$ for its reflected partner.
   Let $J$ be the corresponding direct or reflected physical current
   in the formal word algebra with the standard time profile and index
   $2n+3$ (spatial width $2n+4$). Form
   \[
     v= (J\,P_\ell-(-1)^{|\ell|}P_\ell\,J)\,|\varnothing\rangle ,
     \qquad u=|\ell\rangle ,
   \]
   where $|\ell|$ in the exponent is the parity and $P_\ell$
   prepends the fields in their given order. With $[x]$ the Gram
   vector of $x$ and $A_m$ the [bounded regularized word action on the
   fixed unit vector](ChargeLimit/HeatWordBack.lean), require for every $k$
   \[
     \lim_{m\to\infty}
     \left(\langle[S(1,0)Hr_k], A_m u\rangle
          -\langle[S(1,0)r_k], A_m v\rangle\right)=0 .
   \]
   The heat gap is one. The spatial width stays fixed as $m$ grows.
   Neither term takes a limit of the physical spatial cutoff here.

[`counted_iff`](ChargeLimit/BridgeCounted.lean) proves equivalence to
[`Checks`](ChargeLimit/BridgeConstruction.lean), given totality of the
chosen list. The latter allows an arbitrary covering ball and any one
positive gap for each compact word, tested on all of $D$. In particular
the fixed unit gap costs no extra assumption. The argument extends the
tests one letter at a time on a fixed support ball by closedness of a
graph. It does not pass an unbounded operator through an arbitrary
strong limit.

## Why the comparison suffices

**Removing the heat.** For any
[paired polynomial expression](ChargeLimit/BridgeSeparation.lean)
$(F,H)$ in the calculus, write $\bar F$ for the closed operator and
$K_t$ for heat. For arbitrary vectors $a,b$ and $t>0$,
\[
  (a,b)\in\operatorname{graph}\bar F
  \ \Longleftrightarrow\
  (K_t a,K_t b)\in\operatorname{graph}\bar F
  \ \Longleftrightarrow\
  \forall x,\quad\langle[S(t,0)Hx],a\rangle
                     =\langle[S(t,0)x],b\rangle .
\]
For the reverse direction heat both sides again at $s>0$.
$K_s a$ already belongs to the domain. Commutation of heats,
single-valuedness and injectivity of $K_t$ give
$\bar F K_s a=K_s b$. Let $s\downarrow0$ in the closed graph.
The heated action of $H$ is bounded, which justifies the dense list
in the last equality. [Strong convergence](VECTORS.md) of the two
regularized vectors now gives [the desired graph membership](ChargeLimit/BridgeReadings.lean).

**Putting both theories in one space.** The signed product checks and
charts give local moments. Construct the cyclic domain from those
moments and [embed its completion isometrically](ChargeLimit/BridgeEmbedding.lean)
by sending each word to its prepared vector. Surjectivity onto the
whole Gram carrier is unnecessary. This map sends the empty vector
to the fixed endpoint, intertwines real translations and therefore
[identifies the weak momentum readings](ChargeLimit/BridgeAction.lean).
It also evaluates the formal commutator above. Locality and conservation
give the [same action at all sufficiently large radii](ChargeLimit/BridgeWord.lean)
on this compact word.

**The order of the vacuum argument matters.** The fixed endpoint lies
in the common kernel by the [mixed algebra on the Euclidean space](SMOOTH.md).
Move the single variation onto it to obtain zero vacuum expectation
of every stabilized compact response. Extend by linearity to odd
current forms. Taking the reflected current on the reference tile,
and a sufficiently large outer profile with index at least 11,
gives [zero reference reading and trace](ChargeLimit/BridgeVacuum.lean).
Only at this point invoke [`Cells.charge_criterion`](ChargeLimit/Trace.lean)
to obtain the physical limit pair.

**Returning to the entire domain.** The physical limits act by the
stabilized responses on compact words. The [Schwartz argument](ChargeLimit/BridgeSchwartz.lean)
uses convergence of both the truncated word and its physical charge
image, then closedness, then the word span. Thus the embedded physical
operators agree on their domain with the individual closed Euclidean
actions. The [form-domain identities](FORMDOMAIN.md) and momentum
comparison give the [two algebra clauses](ChargeLimit/BridgeAlgebra.lean).
The remaining single bilinear test, covariance and limit-pair theorems
complete [`Placement.charges`](ChargeLimit/BridgeRealization.lean),
which gives an actual `Paper.Supersymmetry` record together with all
four graph identifications. The aggregate can have many vacua.
Transfer of the Ward tests and [sector resolution](LAWS.md) finish
the signed construction under the listed inputs.

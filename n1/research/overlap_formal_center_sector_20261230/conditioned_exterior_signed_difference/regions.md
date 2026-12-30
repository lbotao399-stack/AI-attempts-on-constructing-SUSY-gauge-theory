# Excess energy of arbitrary translated sets

Here we sharpen [coarse](coarse.md) (K8) to masks of up to
$c\beta$ links, and quantify where [ball](ball.md) (L1)
can have large curvature cost. All probabilities refer to the
actual matched marginals at the first node. For a deterministic
nonempty set $D$ of $s$ unit cubes write $E_D=\sum_{K\in D}E_K$
using the quarter fractions of (K6). Uniformly in the shape,
$$
 \boxed{\quad
  E_m\frac1V\sum_z
     \left(E_{D+z}-C(s+\log\beta)/\beta\right)_+
                 \le C s\,s_*/\beta .\quad}                       \tag{K9}
$$
Uniformity here means one choice of constants for any prescribed
shape. The estimate does not allow the shape to be chosen as a
function of the realized field.

## Nonuniform marks

For any prescribed set $L$ of unit cubes and either marginal,
$$
 \log E_m e^{\theta\beta E_L}\le C V s_*+C |L|                       \tag{K10}
$$
for some fixed $\theta>0$. The untwisted pure estimate even
without the first term follows by covering $L$ by at most
$|L|$ side-two blocks and using the multiple-mark proof of
(K7), say at exponent $1/2$.

For the corrected pure law use F/pressure §2 at power zero,
in the shifted units of (K7). Ignore marks on cubes crossing
tile cuts at cost $O(\beta N^3)$ in the log by boundedness.
Drop the crossing face factors, still bounded by one.
The resulting sixteen open tile integrals $J_i$ have **different**
interior mark patterns. For each $i$ separately glue sixteen
reflected copies of its own pattern into the untwisted torus,
with the heaviest boundary bin and seam-link integration of
(K7). The marks are retained on the reflected internal cubes,
including fractions of faces belonging also to discarded cubes.
They cost nothing extra in gluing since the cube energy is
invariant under reflection. If $Z'_0$ is the shifted untwisted
pure partition integral then
$$
 J_i^{16}\le Z'_0\exp(C(1+\beta)N^3 + C\,16 |L_i|),
$$
where $L_i$ consists of the marks internal to tile $i$.

Take sixteenth roots, multiply, divide by the corrected
partition and apply the untilted bound of F/pressure (3).
Finally Cauchy with CF/probes (H1) and the matched multiplier
bound in (K7) give (K10) with $\theta=1/4$.

## Proof by sampling translates

Except on a set of probability at most $e^{-c V s_*}$ the
following holds for every union $L$ of at most $n$ translates
of $D$, simultaneously for $1\le n\le V$,
$$
    E_L\le C\,[V s_* + n (s+\log\beta)]/\beta.                      \tag{K11}
$$
Indeed pad to exactly $n$ distinct translates, allowing
identical shapes from distinct offsets. The resulting union has
size at most $ns$. Use (K10), exponential Markov and a union
bound with $\log\binom Vn\le n\log(eV/n)\le
C n\log\beta+C V s_*$. The latter follows by splitting at
$n=V/\beta^2$ and monotonicity below that value. The remaining
$\log V$ for the sum over $n$ is absorbed by $V s_*$.

Fix such a field. Suppose a set of $t'>0$ translations is
specified, even after observing this field. Take
$n=\lceil t'/s\rceil$ independent draws from those translations
with replacement. If a cube occurs $u$ times among the $t'$,
then $u\le s$. Its chance of inclusion in the sampled union is
at least
$$
 \frac{nu}{t'}-\binom n2\left(\frac u{t'}\right)^2
             \ge \frac{nu}{2t'},
$$
by the first two inclusion-exclusion terms and
$(n-1)u\le t'$. By nonnegativity, taking expectations of
the union energy and using (K11) gives for the selected shifts
$$
  \sum_{\rm selected} E_{D+z}
      \le C'\,[s V s_*+ t'(s+\log\beta)]/\beta .
$$
Choose precisely the shifts above the threshold with constant
$C'$. Subtract their threshold sum. This proves the pointwise
bound underlying (K9), also when none are selected. Even
a cost $C s$ per shift on the exceptional set is negligible,
proving (K9).


## Consequences

**Common exterior.** Let $D$ be the cubes incident to the
mask of (K6) so $s\le8w$. When $w\le c\beta$ for sufficiently
small fixed $c$, the two thresholds in (K9) sum to at most
half the energy gap $48\pi^2/25$. On common exteriors the
two excesses therefore pay at least half the gap.
Repeat the marginal averaging in (K6) with these excesses.
This proves (K8), including its contribution bounds, for
$w\le c\beta$ with the *same* independence of the translation.
The vanishing-cost ranges stated in (K8) are unchanged.
In fact $c_i=0$ whenever all shared-face components of $W_i$
have fewer than 11,369 links. By PI/geometry (G4),(G6)
at the original collar some component must switch the index
by a nonzero multiple of four, which requires this many links.
The full-mask agreement here is an equality of link fields
outside the mask, with the same binary assignment.

**Spatial contribution.** With $R\asymp\beta^{1/4}$ take
$D$ a ball of unit cubes covering all faces in (L1), for
instance all cubes based within $8R+12$ of the origin.
Then $s=O(\beta)$ and $\mathcal E_R(z)\le C E_{D+z}$ by
bounded incidence. Thus for a sufficiently large fixed $H$
depending on the constants of the radius range,
$$
 E_m\frac1V\sum_z(\mathcal E_R(z)-H)_+\le C s_*,
 \qquad
 E_m\frac1V\sum_z
       (\operatorname{Tr}(\mathbf1_{B_R(z)}\Pi_t)-C')_+
       \le C''s_* .                                                \tag{K12}
$$
For the second inequality use (L1), $Rt=o(1)$ and the
first inequality. Neither side need be translation invariant.
These estimates hold for the **spatial average**. In (R3)
they do not cover the possibility that the majority kernel
itself concentrates on the exceptional centers.


**Erasing larger neighborhoods.** For the remote exterior
of [local](local.md) after (Z6), the total variation distance
of the two laws including the design is at least
$$
 1-C\left(m q s\,s_*/\beta
           +m^2 q s/V+e^{-c'N}\right),
 \qquad s=(1+L)^4\le c\beta,\quad m=m_*.                           \tag{K13}
$$
Here $L$ is the erased radius and $c$ a small fixed constant.
The same is true modulo site frames. This improves the range
of the joint exterior test. It does not improve the individual
patch tests just by replacing their $(Z7)$ error.

First discard designs where some two sampled links have
endpoint distance $\le 4L+100$. Their probability is at most
$C m^2 q s/V+e^{-c'N}$ by sequential sampling among all matches
as in (Z7). Suppose the retained exteriors coincide under
a common design, after choosing aligning frames. Complete
the erased class by (Z3) on each of the original fields.
The two completed represented fields now agree outside the
disjoint edge neighborhoods of radius $L+5$ of the samples,
because a staple has length three. Align fundamental lifts
there by central signs. This only adjusts binary representatives.
In the completed minimal field switch these neighborhoods one
at a time to the protected values. Every face belongs entirely
to one choice as far as changed edges are concerned. Assign its
nearest binary correction. The enlarged cap $v=21/2500$ holds
by (Z3), and the binary field is closed by the cube identity.
Their separation ensures that no unit four-cube can meet two neighborhoods. Each switch preserves all
six flux periods by using untouched parallel two-tori, since
only $Cs<N^2$ faces can change. By the enlarged-collar input
of (Z2) and (Z4) each index increment is a multiple of four.
The two endpoints have different indices. Thus some switch has
absolute charge change at least one.


Only cubes incident to that switch can contribute to the
change. The local charge bound (Z4) and the disjoint
neighborhoods imply that the sum of the two completed regional
energies is bounded below by a constant. By the face-by-face
proof of (Z3), the two **original** regional energies, enlarged
by a fixed number of lattice units, then sum to at least a
fixed $c_0>0$. Take the region at each sampled link to be the
translation of a single ball $D$ of cubes based within
$L+30$ of its tail. This covers all required faces with a
bounded multiplicity factor. In particular one field must
have $E_{D+z}>c_0/3$ at some sampled location $z$.

For each original matched marginal the probability of this last
event is $O(m q s\,s_*/\beta+e^{-c'N})$. Indeed apply (K9)
with $|D|\le C s$, keeping its threshold below $c_0/6$.
This bounds the expected number of high-energy translates by
$C V s\,s_*/\beta$. In the original joint law the conditional
chance of sampling any specified label is at most $C m q/V$
except with exponentially small probability. This proves the
event bound for each marginal including its design. It thus
applies in **every** coupling of these marginals. A coupling
of their remote observations can be lifted to such a coupling
by conditional probabilities. Use maximal coupling of the
observations to conclude (K13). This argument does not require
the conditional sampling rule to hold after recoupling.

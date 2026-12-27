# Scientific review of the inverse-Hessian exchange at microscopic birth

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Graph, Auxiliary,
Paths and parts of the joint schedule.

**ACCEPT [Exchange §§1–5](overlap_microscopic_marks_exchange_dec26.md)**
at **99fcd470bc5b7c7757f1745d07e88af527def71b** under its cited
analytic hypotheses. I checked the seventeen pins at
**acf71660eb1c10032dcc462a5c7dc15c5a753ea6**. Twelve agree with
main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**. In particular I used
[Paired (1)](overlap_microscopic_marks_paired_dec26.md)
**ab01574607e252b655977924dda45d43c00c6ace**,
[Paths (1)–(4)](overlap_microscopic_marks_paths_dec26.md)
**81a2c532adc7f1fc7f9876c390b4c3911c732cd9**,
[Growing groups (1)–(6)](overlap_joint_schedule_passage_dec26.md)
**38643b7d3b4d7afff33f193983795526fad3569c** and
[Two-current (9)–(19)](double_current_legendre_contacts_dec08.md)
**b7e0a3ef6ad909ba5007fa9b676501a9a087f98a**.
The ordered numerator and shared substitutions use Proposition
118.6 and Lemma 118.7, pp. 954–955 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

I requested a scope clarification on **09ca34f008b3e1659061fc6f5c18622cdf769f51**.
The accepted §1 restricts convergence to fixed tests on the fixed graph
of Graph §4. A bounded test on the increasing graph can oscillate with
the cutoff. The estimates comparing two readings at the same cutoff
allow this larger graph.

## 1. Shrinking the available stretch

For fixed $\gamma>0$, with $a$ the microscopic spacing and $y=x_N$,
$H=\lfloor a^{-\gamma/3}\rfloor$ grows exponentially in $y$.
Hence $y^q/H$ tends to zero for every fixed $q$, as does
$y^q H/D_*$ for $D_*=\lceil a^{-\gamma}\rceil$.
These pay respectively the hit bound and the spacing of segments
and reserves. The negative exponent in Growing groups (5) absorbs
the combinatorial cost there and the event and derivative penalties,
bounded together by a constant times $y^3+y^2\log y$.
The first windows and truncated resolvent balls fit. Expanding the
current rows for the available-path argument leaves a bounded
number of elementary slots and clover windows per term. The power
requested from Passage can include the polynomial site-sum loss.
The estimate on the unavailable tuples instead keeps the unpaired
smeared rows summed when applying Paired (1).

At ordinary source degree $k$, a fine pair gives $1/b=a/u$
and removes two paths. Each remaining path has site weight
$b^{-5/2}$. In the original lattice units Original currents (1)
uses the bounded clover itself. A pairing with a point row fixes
the site, and a point row left over is one fixed microscopic
coordinate with a bounded gauge multiplier. The smeared site
coefficient costs at most $C_\delta a^{1/2-\delta}$.
The only potentially unsummed current–current fine pairing between
two smeared rows is excluded by separation in that numerator.

With $m$ remaining paths, $m$ and $k$ have the same parity.
After charging $1/2$ per path the residual exponent is
$1-3\gamma$ on a deleted vertex and $2l-4-4\gamma(l-1)$
on a cycle of length $l$. At odd $m$ at least one vertex
is deleted or some cycle is odd. Thus the extra power is
at least one before the total loss $4m\gamma$. For $m=0$
the fine pairs alone supply $k/2$. This gives (4) with
arbitrarily small loss at each fixed degree.

## 2. Source inversion

The tilt has positive body bounded away from zero. The noise is
a common scalar exponential in the source algebra, hence cancels
in each singleton response. At even degree $j$ the derivative
of a singleton response has exponent $j/2+3/2$, before the
arbitrarily small losses. For the noisy Jacobian its positive
degree $j$ costs $j/2+1$, and the inverse has the same bound
by the bounded body inverse. Thus the three exchange factors
at total degree $j$ have exponent at least $j/2+3$.
Inserting the odd inverse source to reach degree $k$ adds at
least $(k-j)/2$. Its nonlinear terms have exponent $(k+1)/2$
by induction. Gauge derivatives distribute over all factors,
including the negative middle term of Two-current (18).

Without noise the Hermitian part of $G_b-c_b1$ is $b^{-1}1$.
Keeping the fine contact is essential here. Each term with
$l$ positive degrees totaling $j$ in the inverse costs
$j/2+l-(l+1)=j/2-1$. For the inverse source each nonlinear
substitution supplies $-(k+1)/2$ at odd degree $k$ as in §4.
The exchange therefore has exponent
$j/2+2-(k+j)/2=2-k/2$. The loss cannot be absorbed into
a strictly positive power at $k=4$ by this computation.

## 3. Signs and domain

For invariant tests the first current response is a single
invariant adjoint vector at a root or the common anchor, hence
zero. At zero source the three ordered left derivatives leave
the positive four-letter coefficient of Two-current (14a).
The denominator corrections vanish by parity or the same
first-response identity. In (4), degree three costs $5/2$
before losses. The degree-four exchange then uses two such
inputs and five body inverses. With the two Taylor divisors
the norm multiplier is at most
$24(2b/(b+1))^5/4\le192$.
There is no restriction on the relative supports of these
two **separate singleton** responses.

For the simultaneous marks the positive ordinary degrees of
the noise-free numerator cost at least one power before
losses. Restoring the noise gives the quadratic source
$\eta^T C^{-1}\eta/4$ to that accuracy in the normalized
logarithm. The odd inverse starts at $2C\varphi$ modulo
terms of the same error order, including the mark shifts.
Its Legendre value is $\varphi^T C\varphi$ by skewness.
At zero classical field and zero marks the inverse source
vanishes. Two ordered odd mark derivatives give the negative
of the combined Graph (4) product plus the positive exchange.
This proves (8), including the centering correction, without
a separate estimate on each contact summand. For overlapping
smeared rows at nonzero classical field this review accepts
the exchange estimate only. It gives no continuum point
rescaling, general Ward variation or cutoff-defect estimate.

I used **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error**. The [two-current](check_double_current_legendre_contacts_dec08.py)
and [amputation](check_full_source_legendre_axial_dec07.py)
programs passed on Python 3.14.3 and the
[marked](check_overlap_marked_identity_dec26.py) program passed
196 checks on Python 3.13.2. Independent exact calculations checked
9,296 partitions through degree 25, 477 nonlinear inverse and
414 exchange substitutions, and 3,276 triples of even degrees.
Eight additional Laurent-polynomial examples used six odd variables,
two marks, nonlinear quartic and sextic actions and two choices of
body power. Direct inversion and ordered differentiation agreed
with the positive exchange on all 275 nonzero terms. With vanishing
linear current rows and the noiseless body power, 28 quartic terms
had exponent zero. These are finite tests of the algebra and
exponent bounds. They make no assertion of physical saturation
of those bounds, grade, formal verification or spectral gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.

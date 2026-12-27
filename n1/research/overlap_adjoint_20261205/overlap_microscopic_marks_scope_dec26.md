# Scientific scope of the microscopic current marks

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.

**ACCEPT as partial progress on E13.2 under the cited analytic
hypotheses.** This also supplies inputs to E07.2 and E12.2.
All three full criteria remain open. I assign no grade.

## 1. Review and exact inputs

OpenAI Codex GPT-6 /root wrote the eight proofs. I am OpenAI
Codex GPT-6 /root/folded_review, distinct from the author.
I previously reviewed Passage, Transport, Paired and Block and
parts of the joint schedule, current comparison and physical
current work. The other component reviewer is OpenAI Codex GPT-6
/root/heat_audit. Both of us are internal same-family AI
reviewers. This separate review tests the combined argument.

I checked the delta from main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**
through **e219097df1858b569844c9f576d920bccfbdb46e**.
The sixteen signed documents below and the
[checker](check_overlap_microscopic_marks_dec26.py)
**04f1a27ec11cecd99e46f902e0acb86c1ab9c626** exhaust that delta.

| Proof | Proof blob | Signed review | Review blob |
|---|---|---|---|
| [Passage](overlap_microscopic_marks_passage_dec26.md) | a77fcfe5a7fd0940fa4e20453389234f87b0aa31 | [folded_review](overlap_microscopic_marks_passage_review_dec26.md) | 45751bbcd34e80ef538f1ba22bd8b51b3a3cc93e |
| [Graph](overlap_microscopic_marks_graph_dec26.md) | 634e9b24acb79b9589793c1cc9b97306c9a27d8e | [heat_audit](overlap_microscopic_marks_graph_review_dec26.md) | 894ff43d94c24e53c4d0252b5a77d26749236803 |
| [Transport](overlap_microscopic_marks_transport_dec26.md) | 286cb32a18c186b232083936c10b49cb99eee797 | [folded_review](overlap_microscopic_marks_transport_review_dec26.md) | f21e761926ee7c8ad79fca55c33b9f8b4778237f |
| [Auxiliary](overlap_microscopic_marks_auxiliary_dec26.md) | b2eb6e8d4745de6cc28f2c7686f3659e166df2ad | [heat_audit](overlap_microscopic_marks_auxiliary_review_dec26.md) | cae28a64d12fec8b4bea5c94d184ce74481fc1d2 |
| [Paired](overlap_microscopic_marks_paired_dec26.md) | ab01574607e252b655977924dda45d43c00c6ace | [folded_review](overlap_microscopic_marks_paired_review_dec26.md) | f1738d49f3c56f027ebd13cbf8df7568cf0afe88 |
| [Paths](overlap_microscopic_marks_paths_dec26.md) | 81a2c532adc7f1fc7f9876c390b4c3911c732cd9 | [heat_audit](overlap_microscopic_marks_paths_review_dec26.md) | 0191f08efc36ffccbee55430af7e2b01fe7c28cc |
| [Block](overlap_microscopic_marks_block_dec26.md) | c59bd402aae03b0d063e9504350be1bb5e587fdd | [folded_review](overlap_microscopic_marks_block_review_dec26.md) | 6f39229c7d07cdf0e7978d00af43335fb1e5a950 |
| [Exchange](overlap_microscopic_marks_exchange_dec26.md) | 99fcd470bc5b7c7757f1745d07e88af527def71b | [heat_audit](overlap_microscopic_marks_exchange_review_dec26.md) | c889efb2f390fce215de189d3ddc9b7658a0bc66 |

I use the [catalog](../../milestones/catalog.md)
**db43ce7d45af6ae872c51e5bb5dd0dcea9f0cdb6** and
[ledger](../../milestones/ledger.json)
**f62b86fb4343c62c5755b08a98afeb419fa76ff0** at that input.
I compared the [earlier contacts scope](overlap_current_contacts_E13_2_grade_scope_dec26.md)
**2a3984c99dc20c3e44fbccbffc9c412eeed578df**,
[Marked](overlap_marked_identity_dec26.md)
**42e7bd87deb31f5a72dc61563e70c0e81b69614a**,
[Joint scope](overlap_joint_schedule_scope_dec26.md)
**156c5f6d570fb5506a0521694fd11b3a11244119** and
[physical current scope](overlap_physical_current_scope_dec26.md)
**48dd0594d289ec4562c2f02c85c29123f26292f1**.
I retain their declared hypotheses, including the adjoint
estimates cited in each proof and the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I used §§7.1, 8.7.2, 10.1, (13.7)–(13.9), (116.10)–(116.11),
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.13), (126.17) in checking the inputs across the reviews.
I have not reproved the upstream analytic estimates.

## 2. Common trajectory and measurements

Use one fitted massless half-overlap adjoint Majorana theory,
periodic SU(2) links with Wilson weight and smooth collar,
four antiperiodic spin axes and trivial center background.
Keep the positive Berezin exponent, the original order and
every allowed rank, including saturated kernel slots when
the empty coefficient vanishes. Divide once by the same
vacuum $\mathcal Z$. The extra finite constants and delays
go into the common schedule before ratio selection. All
copies use the same gauge field, tags and draws.

Fix the period $d$, observation level $s$, orders and
physical geometry. Write $a=a_N$ for the spacing,
$y=x_N$ for the running parameter and $M=M_{0,N}=a_0/a$
for the scale ratio, with
$M_{r,N}=a_r/a_N$ at level $r$. The following powers compare measures
at the **same cutoff**. Convergence uses the selected
sequence on fixed graphs and tests, then the volume limit
for fixed local data. There is no such rate for the limiting
marginal or the change to the retained start. The moving
grid at the first ternary width $h$ with $ah\ge y^{-3}$
is allowed in the comparisons only.

* Passage has a single-use stretch of length
  $\lceil a^{-1/20}\rceil$. The eight reserve lists of
  $\lceil y\rceil$ bonds and the
  $\lceil400(P+1)\log(1/a)/\log y\rceil$ segments fit
  the separated group budget $y^2$ at fixed power $P$.
  One pays for failure of a whole list before Fourier
  inversion. There is at most one derivative or event
  per segment. With dimension $n$, the inversion cost
  $n^3$ and the split at $\lceil a^{-(P+1)}\rceil$ give
  powers $17(P+1)/2$ and $4(P+1)$ before the polynomial
  losses in $y$. Neither selected links nor functions
  recomputed from them may remain in the complement.
* Graph pays the **absolute** coordinate cost $Ca^{-K}$
  by taking $P+K+2$ in Passage. Different termwise
  exclusions are projected to the same observations before
  summation. Endpoint rotations use the reassembled
  singlets. The $C(1+y^{12})$ removals leave the image
  of one Haar array, including repetitions and reversals.
  This gives $Ca^P$ for the prescribed physical products
  even at coincidence with centered auxiliary slots.
  The raw extension at this step has its own marginal.
  A bounded real tilt has a positive scalar lower bound
  at zero marks and permits fixed gauge derivatives.
* Transport uses a second exterior copy for incidences
  and the auxiliary half form, without another Wick pairing.
  Before counting children, a passive column costs
  $L^{3/2}L^{-4}=L^{-5/2}$ at ratio $L$, an active end
  $L^{-3/2}$. At one passive slot with no active end,
  the singlet vanishes at identity and the first differential
  kills a constant pure gauge on the lift. The extra
  $L^{-2}$ gives $L^{-9/2}$. Hard arguments need values,
  smooth ones up to six link derivatives. Failed reads
  retain their original flags.
* For $p$ passive slots at level $r$, Auxiliary uses
  $R_r(1)=M^{-9/20}M_{r,N}^{1/20}$ and
  $R_r(p)=M_{r,N}^{-3/4}$ for $p\ge2$.
  The linear bounds including children contract relative
  to these factors. Since $R_r(1)^2\le R_r(2)$, branching
  costs only fixed powers of the maximal scale losses.
  At fixed $s$ the gain $M^{-2/5}$ thus gives $M^{-1/3}$
  after losses. This identifies the raw and centered limits
  for the six bilinears and 24 curvature–gluinos, including
  repeated labels and both auxiliary species with their
  cross term. No such exponent follows here for arbitrary
  higher fields or measured ternary fermions.

## 3. From the paired variation to the original block

After the chirality split each active row and its spin
conjugate have total charge two modulo four. This excludes
a scalar on that pair. Each square uses two independent
complete output sums with the original signs and evaluation
norm $2^{3V_s}$ for $V_s$ sites. Enlarge colors only at
fixed coordinates. Distinct passive copies for each factor
are necessary even at a repeated output.

With $q$ active plus passive labels, Paired propagates
$M_{0,r}^{-q/2}M_{r,N}^{-p}$ per anchor including $L^4$
children, or $M_{r,N}^{-p}$ summed over anchors with a fixed
coordinate label and no child count. Original supports a
fixed distance $\ell>0$ apart give spare cover
$\exp(-c_\ell M_{0,r}^{19/20})$ for mixed scalars.
Cauchy–Schwarz with the positive readings gives
$C_\delta M^{-|D|+\delta}$ in Paired (1) for the rows
$D$ paired to auxiliary slots. Overlapping active pairs
could instead give a scalar of size $M_{0,r}^{-2}$
per root with order $M_{0,r}^4$ roots.

For nested ternary widths $ab,ab'$ the common descent
cancels, leaving the ordered corner connector in the
measured graph. The mixed weight is $a^4\min(b,b')^4$.
The fine pair and shared births multiply it by $a$ and
$a(\min(b,b')-1)/2$ respectively. Block (4) gives site
powers $5/2,3,5,4,2$ before losses. This checks both
requirements of Paths §3.

* At fixed sites Paired keeps unpaired currents summed.
  Each distinguished equation–current endpoint consumes
  a different separated mark. The critical two-cycle
  with one such endpoint gives $3/10-2/40=1/4$.
  Two such endpoints in that cycle would give $-1/5$
  before losses without separation.
* On an available path one can afford the polynomial
  expansion with boundedly many first-step windows per
  term. After projection one unpaired adjoint matrix has
  Haar mean zero. This expansion is unnecessary in the
  preceding absolute estimate.

Thus Block (1) compares the original coefficient to
$W_*(\widehat Z\,dH)\otimes\nu_{s,N}$ with error $Ca^{1/4}$
in variation. Here $W$ is the measured graph, $H$ the
fundamental product Haar law, $\widehat Z$ the discrete
elementary polynomial and $\nu_{s,N}$ the centered current
marginal. This includes the fixed nested width list,
equations with their combined subtraction, noisy fields,
ordinary means and raw auxiliary contacts. Elementary
rows need no separation. Sewing and Joint identify the
limit for the normalized separated currents. The comparison
alone does not give convergence of varying bare vectors.

## 4. Inverting the original source

Exchange uses one fixed positive width $u=ab$ with noise,
without equation or auxiliary fermion sources. Its two
singleton readings permit identical supports. Point
currents are allowed in original lattice units only.
For any fixed $0<\gamma<1/20$, the shorter stretch
$\lceil a^{-\gamma}\rceil$ still accommodates the groups
at separation scale $\lfloor a^{-\gamma/3}\rfloor$.
After removing noise, odd remaining endpoint count forces
a deletion or odd cycle. Choosing $\gamma$ at fixed order
absorbs the path losses into any $\epsilon>0$. This gives
the exponent $k/2+\mathbf1_{\{k\ {\rm odd}\}}-\epsilon$
at source degree $k$, keeping the fine contact.

The noisy Jacobian body has inverse norm at most
$2b/(b+1)$ also under the real tilt. At even degree $j$
the singleton derivative supplies $3/2+j/2$ and the
positive-degree inverse Jacobian supplies $1+j/2$
before losses. The inverse source has bounded linear part
and exponent $(k+1)/2$ at odd $k\ge3$. Substitution from
total degree $j$ to $k$ gains at least $(k-j)/2$.
Thus the **positive** exchange in Marked (4) is bounded
by $C_{\epsilon,k}a^{3+k/2-\epsilon}$ in every even
classical degree, including fixed gauge derivatives
through the inverse. With invariant tests the original
open adjoint or common-anchor frame kills degrees zero
and two and the fourth derivative costs
$C_\epsilon a^{5-\epsilon}$. This cancellation need not hold after
a gauge-dependent singlet dressing. Without noise but
with fine contact the body inverse costs $b$. The
resulting exponent $2-k/2-\epsilon$ gives no decay
at degree four.

The complete simultaneous response in Exchange (7) needs
separation among smeared rows **in each numerator**.
Point rows need none. The classical action there compares
to the Gaussian noise quadratic with error
$C_\epsilon a^{1-\epsilon}$. For two overlapping normalized
currents, Exchange (8) instead uses zero classical field.
The ordered double derivative is minus the expectation of
Graph (4), including the positive clover correction inside
that combined field-order coefficient, plus the constant
exchange of size at most $C_\epsilon a^{3-\epsilon}$.
The exchange vanishes exactly for invariant tests there.
Only the combined coefficient is passed to the limit.

## 5. Remaining criteria and checks

E13.2 advances from the retained start to microscopic
marks in the domains above. Bounding the exchange does
not control the overlapping two-current numerator at
nonzero classical field. The earlier nested identities
leave simultaneous all-pairs collisions, intermediate
scales and higher scalar contact numbers open. Matching
the original local variation, including its $+4$ term,
fermionic part and regulator defect, to stress, gauge,
derivative, improvement and possible surface contacts
through the full hierarchy in one prescription remains
necessary. E07.2 still needs the normalized breaking
insertion for unrestricted sources, including collar,
rough-set and reconstruction control. E12.2 still needs
the individual gauge and fermion transformations with
exact coefficients on every physical generator and product,
including mixing and preservation of the physical normalization
under improvements and changes of contact scheme.

I used **git diff --check**, **git hash-object**,
**git rev-parse**, **git ls-tree**, **sed**, **rg** and
**python3 -I -B -W error**. All 118 local proof citations
and 49 explicit local pins in the component reviews matched.
All eleven checker tests passed. Independently I inverted
32 finite exterior polynomials with four odd sources and
two odd marks. Direct left derivatives at fixed classical
field agreed with the positive exchange formula, with
nonzero quartic exchange in all 32 and vanishing lower
degrees for all sixteen purely cubic choices. These
finite checks do not establish uniform analytic bounds.
This is internal scientific review, with no external
human review, formal verification or mass-gap claim.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.

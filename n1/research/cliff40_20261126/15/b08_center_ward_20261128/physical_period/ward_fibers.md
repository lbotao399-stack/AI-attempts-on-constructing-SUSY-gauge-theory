# Conditional Ward signs under a continuously varying temporal bond

Wilson–Majorana B08.3, issue 149, input `a9fb999926bace9ea50329e0d1c2a5e93974c366`. Li Botao, human operator. OpenAI Codex, calculations and implementation. At the stored eight-sweep exteriors fix every link except the temporal bond at time $N-2$ and spatial index given by the seed modulo $N^3$. Its two endpoints are outside every source and sink clover at the admitted periods. Each of the two independent histories can vary its own bond over the entire group. These restricted measures include the exact conditional Wilson action and oriented Majorana sea on the free bonds. The two different spatial exteriors still require a choice of relative weight.

### Covariance and vacuum certificates

In the existing [signed bond formula](conditional_review.md) let $G=D_m^{-1}$ at the anchor. The change of the stencil has the form $EHF$ with isometric injection $E$, coordinate extraction $F$, and $\|H\|\le2$. Its rank is at most eight. The [spatial certificate](spatial_gap.md) supplies $h>0$ with $\operatorname{Re}D_m\ge hI$ over the entire temporal fiber. For each of the twelve columns of $GE$ we compute an iterate, apply the original normalized-link stencil to it by interval arithmetic, and bound its solution error by the residual norm divided by $h$. Write $X$ for the twelve iterates and $e$ for the square root of the sum of these twelve squared error bounds. Then $\|X-GE\|\le e$. The dyadic matrix $FX$ consists of selected entries of those iterates. For its Gram matrix, summing the absolute entries in each row and taking the square root of the largest sum bounds $\|FX\|$. Adding $e$ gives the certified upper bound on $\|FGE\|$ in the replay. All square roots in that replay round upwards to the next multiple of $2^{-80}$.

Write $u$ for this norm bound. Whenever $2u<1$ the Neumann bound gives $\|(I+HFGE)^{-1}\|\le(1-2u)^{-1}$. At most eight eigenvalues of $HFGE$ are nonzero, counted with algebraic multiplicity; each has modulus at most $2u$. The squared vacuum ratio is $\det(I+HFGE)$ and the [spatial orientation](spatial_gap.md) fixes its positive square root. Thus uniformly in the proposed link,

$$
 (1-2u)^4\le P_m(\text{new})/P_m(\text{old})\le(1+2u)^4 .
$$

For a signed sink row $L$ and source column $b$ the change in the vacuum-normalized contraction is exactly
$$
 -LGE(I+HFGE)^{-1}HFGb.
$$
The four source iterates give bounds on $\|FGb\|$ by adding to the norm of their extracted entries the corresponding certified source residual divided by $h$. For each sink row we enclose each complex contraction of $L$ against the twelve supplied iterates, including both translated sink slices with their relative minus. This gives a Euclidean row norm bound for $LX$. Add $12N^{3/2}e$ to bound $\|LGE\|$. Indeed each normalized clover-plane vector has norm at most two; a Clifford matrix in each of the six planes has unit norm. The centered translates have total absolute weight one. Thus $\|L\|\le12N^{3/2}$. The product of the two row bounds and $2/(1-2u)$ bounds the scalar change. Adding the four spin contributions to the original dyadic trace intervals encloses both projections at every replacement. The [exact fixture](certify_check.py) checks all 48 real squared magnitudes of complex sink contractions, including a site-dependent gauge transform, and the [point-source test](check_bond_certificate.py) covers both masses and seam positions.

### Allowing every exterior link to move

Let $\eta=2^{-75}$. Around each of the two fibers allow all other fundamental links to vary simultaneously by quaternion chord at most $\eta$. Each perturbed field is compared with the point on the original fiber carrying the same free link. All eight-sweep exteriors in this calculation have $h>1/800$. An adjoint rotation changes by at most $2\eta$, by applying the two unitary multipliers of conjugation in succession. On one axis the two spin projections are orthogonal and the forward and backward shifts have norm one; the whole directional hop thus changes by at most $2\eta$. All four directions cost $8\eta$. The two inverse norms are bounded by $1/h$ and $1/(h-8\eta)$, and the inverse difference by $8\eta/[h(h-8\eta)]$. Positivity of the oriented Pfaffian throughout this tube follows by accretivity and continuation to positive mass.

Telescoping the four unit factors in a plaquette costs $4\eta$. The half-sum of the four oriented quaternion vectors in the clover costs $8\eta$ per plane. Summing the six planes costs $48\eta$ for its pointwise spinor map. Thus the sink and source perturbations cost $48\eta N^{3/2}$ and $48\eta N^{-3/2}$ respectively, with endpoint norm bounds $12N^{3/2}$ and $12N^{-3/2}$. The inverse identity and the four spin terms therefore bound the change in either projected row by

$$
 4\eta\left(\frac{576}{h-8\eta}
 +\frac{1152}{h(h-8\eta)}+\frac{576}{h}\right)<10^{-12}.
$$

The replay adds the exact rational expression to every interval before testing signs. Each tube has an interior of strictly positive product Haar measure at its period.

### Independent draws and the October gauge observation

Use the original ordered numerator $s_2\tau_1-s_1\tau_2$. On either exterior its normalized row average under any positive law on the free bond lies in its certified intervals. The signed physical one-bond conditional is positive on these exteriors by the spatial certificate. The same conclusion holds after a positive common observation reweights the two components. Products of the corresponding two independent row averages give the entries checked by the [fiber replay](replay_fibers.py).

At period 36 with the original time origin and either endpoint mass, fix any internal laws on the hot and cold fibers. The numerator as a function of the effective hot-to-cold weight ratio has positive constant and negative quadratic coefficient before normalization. It has a unique positive root. Its sign is positive at $6/5$ and negative at $8/5$. The normalized denominator exceeds $6/10^{14}$ on $[6/5,8/5]$ by the endpoint and concavity tests. This is a root in the weight ratio.

For two possibly different coarse observations, let $c,h$ be the cold and hot masses after the first observation, and $C,H$ those after the second. If the four ordered fiber means in order cold–cold, cold–hot, hot–cold, hot–hot exceed $\varepsilon,\varepsilon-b,\varepsilon+2b,\varepsilon$ respectively, their combined normalized mean exceeds $\varepsilon$ whenever $cH\le2hC$. To see this, subtract $\varepsilon(c+h)(C+H)$ from the unnormalized mean: the remainder exceeds $b(2hC-cH)$. A common observation gives equality of the two hot-to-cold ratios.

For two outgoing gauge configurations $V,W$ at one actual October step, take $d$ equal to $|\beta\,\mathrm{penalty}|$ times the sum of their fundamental quaternion chord lengths over outgoing links. Every tagged noise density changes by a factor between $e^{-d}$ and $e^d$, and the positive shared tag weights sum with the same bounds. Integrating over either incoming fiber proves $cH\le e^{2d}hC$. Thus $2d\le\log 2$ suffices. The same argument after any previous normalized gauge pushes applies the last-step comparison under the two incoming component laws. The [Lean comparison](OctoberWardOdds.lean) verifies the ordered-weight inequality and the two-field ratio comparison on the recovered October step. The probabilities of the two fine fibers in the unrestricted physical integration and the unrestricted endpoint signs remain open.

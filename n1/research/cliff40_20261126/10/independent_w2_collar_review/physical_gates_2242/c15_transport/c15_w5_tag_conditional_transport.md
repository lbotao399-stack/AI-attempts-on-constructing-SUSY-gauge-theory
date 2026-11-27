# C15 W5: fixed-field tag support and the first missing transport estimate

Pins: October native source yang-mills-group/OpenAI-YM-20261028 at
3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/Block.lean Git blob
b5b53828c5fb3fe94e1a69a4b0a24625371290ad, lines 32–51 (endpoints and tag
measure), 53–79 (K and subsequent fine Haar integral), 123–133 (bond prior
sums to one at fixed frames). W5 normalized_conditional_gauge_derivatives.md
blob b87daed94a7e569aea587fe8b4033055e2efeb62 lines 44–85 (actual tagged lift
with full incoming rho*f; explicitly no spatial mixing assumed).
open_covariance_supplier.md blob d22e3ef62262c49bdce75d7f5fe1a6a9ae8e43f7
lines 460–466, 500–523 (open-word covariance decay and gauge support exist,
but do not pay Eq.41 density/denominator responses). All bounds below keep
ordered, independent edge directions; no gradient restriction.

Fix U,V and first sum the unused and used native bond choices, without changing
their valid priors. Conditional on endpoint site frames the bond choices are
independent, with edge factor g_e=sum prior_e exp(z r_e), |r_e|<=1,
z=beta_rep*penalty. Global noise normalizer cancels in this conditional tag
law only. On the periodic four-dimensional lattice, changing one adjacent
frame causes a log-density ratio oscillation at most 4|z| per bond and
therefore TV influence at most tanh(m|z|) if m parallel positive labels join
the same sites. This uses the density-tilt inequality TV<=tanh(osc/4).
Summing at most eight incident labels, with tanh(mx)<=m*tanh(x), gives
q<=8 tanh(|z|); this also handles side two and no self-interaction contributes.
This is uniform over U,V, not merely near the identity, and independent of
the number/density of eligible tag values; single-site support is the
original frameMass support at this fixed U.

For bounded marks F,G on disjoint frame supports A,B (or on marked bond tags
after replacing each with its local conditional mean given its two frames),
Dobrushin comparison under q<1 gives
  |Cov(F,G | U,V)| <= osc(G) sum_{x in A} osc_x(F) q^dist(A,B)/(1-q).
Indeed pin B to any two feasible values, compare the two laws on B^c, and
sum paths of the nonnegative influence matrix from x to B; before length
dist(x,B) there is no such path and each row-mass is <=q^n. Oscillation of the
conditional mean then bounds its covariance with G. Overlapping marks instead
use the direct bounded estimate (and include conditional bond contacts).
For a local rooted F with bounded support radius R, the bound sums
arbitrary signed edge direction magnitudes weighted by (1+d(root,e))^P
by counting at most 8 oriented endpoint labels per site and the 4D shell
product: N(r)=sum_{|S|<=4} binom(4,|S|)2^|S|binom(r-1,|S|-1), r>=1;
N(0)=1. One must pay any enlarged connector/word support radius R and root
cover factors separately, rather than price them as single bonds.
With exponential reserve b, a finite sufficient shell bound requires
q exp(b)<1; with any fixed polynomial P and q<1 it is finite.
At the old diagnostic beta_rep=1/17, penalty=2, exact q<16/17 gives b<log(17/16)
sufficient; a fixed exact b=1/20 works (exp(1/20)<20/19<17/16).
No source supplies that beta/penalty or ratio as a native Calendar
admission along the physical W5 sequence, nor that the resulting price is
small enough for its root smallness test. Even at q=16/17, the unweighted
shell geometric majorant is already 33^4, before (1-q)^-1 and multiplicities.

Decisive whole-law gap. Put E0=E[.|U,V] over all original tags at fixed U;
then E_V over the original reweighted U marginal (not bare Haar). Exact
two-mark law of total cumulance reads
  Cum(F,G,H) = E_V Cum0(F,G,H) + Cum_V(f,g,h)
       + Cov_V(f,Cov0(G,H)) + Cov_V(g,Cov0(F,H))
       + Cov_V(h,Cov0(F,G)),   f=E0 F,etc.
For one mark, Cov(F,G)=E_V Cov0(F,G)+Cov_V(f,g), so even perfect tag locality
does not control the second term. At z=0 disjoint native support tags
factor exactly at fixed U; conditional means still depend on U through
the nearby fine connectors and branches. The raw joint term integrates both conditional means at the same U;
only the disconnected subtraction uses independent copies of U. Ordered angle contacts at a repeated edge appear as
a covariance with the local contact mark and obey the same decomposition.
A one-edge exact algebra check: deterministic conditional scores depending on
a two-valued shared U have zero tag covariance and nonzero full covariance.
This is a logical countercontrol only, not a stand-in for the physical
input law. In particular increasing separation does not make the claimed
implication true without information on U.

Minimum native supplier for the first missing term: in the actual reweighted
U marginal for the admitted (history,V), exhibit a uniform root-cover-weighted
covariance inequality for the actual conditional means of the locally rooted
source coefficient and each edge score, including proved truncation budgets
for the dependence of E0 on all V; for j=2 pay the displayed outer cumulant
and all three outer covariances plus the repeated-edge contact. If a mixing
rate lambda for the outer measure is available, it must dominate the actual
exponential reserve b after the support/truncation losses; polynomial-only
outer decay converts to count times transport only when an
assumed power d^-s obeys s>P+4 at this one-contact stage, since shell counts
grow cubically. This assignment proves the inner conditional covariance
bound, not the missing outer bound, nor an all-orders rooted price.


# Exact beta/mass scope of the finite N6 Gauge/Pf vacuum estimate

This uses the same original unpinned AP native raw-Wilson charge normalization,
not a physical marked, terminal-conditioned or cutoff-uniform estimate. The
four choices were chosen by a numerical sweep and then certified exactly;
they are practical near-maximal candidates of this bound, not the exact
global optima over radius/net size.

Run python3 beta_mass_family.py. All decisions are rational. The spatial
Green diagonal specified in the prior Haar proof comes from Fourier sum,
141200561/467026560. For each eta use downward mean-square root, upward
fluctuation, a=their difference, and s=up(sqrt(2eta))/a. Optimized chord-net
radius delta=s/432 balances 5184 simplex powers and 1296 site labels.
Integer node count and conservative upward q=(s+144delta)^2 give the same
inverse-factorial bound. Charge Pf absolute cap 21^3888<10^5141.
On the positive rooted-tree cap, use independent count 3889, one-link
Haar h>.21r^3, action average at most A=6*3889*(3r²/10), and Jensen.
The AP-floor and momentum Weyl argument are unchanged; temporal cos
sqrt(3)/2 is enclosed rationally; each square-root uses integer rounding
down on spacing 10^-6. Use ln(10)>23/10 from its positive atanh series
to certify the Wilson factor, no transcendental rounding decisions.

Simple uniform sufficient scale rule: let eta*=599/20000000, r*=387/2000
(the beta8 row). For eta=eta*/z², z>=1, reuse the eta* amplitude bound;
scale delta by 1/z, which scales total squared threshold by 1/z² and
raw net size by z². Therefore Haar probability upper bound scales as
z^(-2*(5184-1296))=z^-7776. Replacing old integer node-count floor by its
real bound costs <2 at baseline (M>2V, binomial comparison). The product
spectral bound only improves for smaller eta. Wilson Jensen costs
exp(A*(beta-8)), where A=6*3889*3r*²/10. Since (34A)/(23/10)<3888,
for beta>=0 and beta<=8+34*log10(eta*/eta), negative/positive weight is
<2e-4 uniformly. This is sufficient, not an inversion theorem or cutoff
renormalization law.

At the archive base |m|=1/5184 the numerical search of this bound is
vacuous even at beta0 (roughly 2839 decimal orders deficit). That does not
refute the true same-law normalization or Pf-positive prevalence there.

# A uniform center-flux gate for the known near-pole negative-sign mechanism

The [known #53 negative Pfaffian field](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/work/27-october-ym-majorana/n1/research/october_ym_majorana_20261124/wilson/mass_root/negative_flux_pfaffian.md)
has small adjoint plaquettes and a singular gap of order
\(|m|\asymp1/\beta\) on legitimate fundamental links. Its
odd adjoint index is carried by nontrivial mod-two center flux.
This gate estimates exactly that flux class **at fixed adjoint
geometry**, with no Pfaffian sign stipulated. It does not bound
negative contributions with other mechanisms or close the
physical sign ratio.

Take any adjoint \(\mathrm{SO}(3)\) link assignment and any choice
of fundamental lifts on each link. Suppose all face half-traces
obey \(|q_P|\ge a\), with \(a>\sqrt3/2\). Let \(s\in\mathbb F_2^{P}\)
mark negative \(q_P\). Then \(d s=0\). Indeed the exact nonabelian
cube relation is a product of the six appropriately conjugated
or inverse transported face matrices equaling \(I\).
Remove each central sign: the six corrected factors have distance
no more than \(\arccos a<\pi/6\) from \(I\) in the unit
quaternion bi-invariant metric. Their product therefore cannot
equal \(-I\), of distance \(\pi\). Thus the original product
contains an even number of central minuses on every cube.
Any change of lifts adds a coboundary, so the
class \([s]\in H^2(\mathbb T^4;\mathbb F_2)\) is fixed by the
adjoint geometry in this uniformly smooth region.

An exact Haar disintegration over fundamental link signs (uniform
on each independent sign) gives the conditional Wilson gauge factor
\[
 \frac{e^{-\beta E_+}}{|\operatorname{im}d_1|}
 \sum_{x\in s+\operatorname{im}d_1}
       \exp[-2\beta\sum_{P:x_P=1}|q_P|],
 \qquad E_+=\sum_P(1-|q_P|).
\]
This is the original **signed** integrand multiplied by the
unchanged oriented Pfaffian \(p(\operatorname{Ad}U)\); the latter
is exactly independent of the lifts. The normalization factor
is exact because each attainable syndrome has the same number
of link-sign preimages.
For \([s]\ne0\) at least one coordinate two-torus evaluation
is odd. On a cubic torus its \(N^2\) parallel translations
are homologous and disjoint as sets of plaquettes, each
requiring one marked face. Therefore every \(x\) in the coset
has \(|x|\ge N^2\), including odd periods. In a rectangular
torus the corresponding minimum is the product of the two
transverse periods.

At \(\beta=(4/K)\log N\) set
\(r_N=6e N^2 e^{-2a\beta}\). When \(r_N<1\),
\[
 \sum_{x\in s+\operatorname{im}d_1}\!
 e^{-2\beta\sum_{P:x_P=1}|q_P|}
 \le\sum_{k\ge N^2}\binom{6N^4}{k}\,e^{-2a\beta k}
 \le\frac{r_N^{N^2}}{1-r_N}.
\]
In the last inequality use
\(\binom{6N^4}{k}\le(6e N^4/k)^k\) and \(k\ge N^2\).
This is \(\exp[-c\,N^2\log N]\) for \(K<4a\),
including \(K=1\). The zero-flux class, by contrast, always
contains an exact unit vacuum term in the same face-sign sum.
The cost is insensitive to whether the field has small singular
values, is precisely at a pole, or has a negative \(p\).

## Actual normalization condition left by this gate

Let \(Z_+\) integrate \(e^{-\beta E_+}|p|/|\operatorname{im}d_1|\)
over the uniformly small-adjoint-plaquette region with the original
adjoint Haar marginal. The absolute contribution of its nontrivial
flux part divided by the actual signed \(Z\) is consequently at most
\[
 \frac{Z_+}{Z}\,\frac{r_N^{N^2}}{1-r_N}.
\]
For this *specific known sign mechanism*, a bound
\(\log(Z_+/Z)=o(N^2\log N)\) would suffice. The broad #53
absolute-Pfaffian pressure estimate of order
\(N^4\beta^{-3/2}(1+\log\beta)^2\) is too large even if it were
available for this different all-plus reference. No assertion of
such a comparison is made. Nor does the lemma show that the
zero-center-flux sector has positive Pfaffian at
\(-\beta m\ge b_{\rm pole}\), or that adjacent rough adjoint
regions have negligible signed weight. It isolates the concrete
topological sector cost, not an evasion of the signed
normalization requirement for the global near-pole high
resolvent or source propagation.

## Stronger comparison with the complete zero-flux center bubble sum

There is a sharper variant at **any fixed \(K>0\)** that does
not discard local center fluctuations. For fixed magnitudes
\(a_P=|q_P|\), write \(\mathcal Z_\eta\) for the above nonnegative
center sum over cocycles of class \(\eta\), with all finite
plaquette weights kept. In the dual plaquette graph declare
adjacency by a shared dual edge. Each connected component of
a closed plaquette set is itself closed: at any dual edge all
incident occupied faces lie in the same component, so its
even-incidence equation is inherited. Connectivity is purely
combinatorial, and its degree is at most \(4(6-1)=20\).
The total class of a set is the mod-two sum of the classes of
the components. Every connected component of nontrivial class
has at least \(N^2\) faces by the same translated-plane argument.

Delete **all** components of nontrivial class from a set in
a sector \(\eta\ne0\). What remains lies in sector 0 and
includes all the original local center bubbles. The weight
is a product of the remaining weight and the deleted
individual component weights. Summing over all compatible
deletions is bounded above by forgetting their disjointness,
and then by \(\prod_\Gamma(1+w_\Gamma)-1\) over all connected
nontrivial closed components. Thus for the exact full bubble
reference in the same adjoint geometry,
\[
 \frac{\mathcal Z_\eta}{\mathcal Z_0}
   \le e^{S_N}-1,\qquad
 S_N\le 6N^4\,\frac{(400e^{-2a\beta})^{N^2}}{1-400e^{-2a\beta}}
 \quad \bigl(400e^{-2a\beta}<1\bigr).
\]
For the bound on \(S_N\), fix a root plaquette and an ordering
of neighbor lists. A connected k-set is encoded injectively
by the depth-first traversal of its deterministic spanning
tree: the vertices visited reconstruct the set. The word has
length \(2(k-1)\) over at most 20 neighbor labels.
The conditional ratio is therefore bounded above by
\(\exp[-(8a/K+o(1))N^2\log N]\) on the logarithmic family.
For \([s]\ne0\) the denominator \(\mathcal Z_0\) is the center
bubble sum of the action *twisted by that flux class*, not
an available conditional sector of the original untwisted
history. Its integral relative to the original signed \(Z\)
remains an explicit analytic requirement. This result gives
the exact gain from the known flux obstruction while retaining
all center bubbles, but does not compare signed adjoint
weights in unrelated flux classes or identify every Pfaffian
sign defect with this topological class.

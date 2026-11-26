# Six-color extractor for elementary plaquette edge reads

This sits between the [all-distinct witness hypothesis](hit_plaquette_witness.md) and the [disjoint-patch hypothesis](hit_bad_patch_tail.md). It is a combinatorial implication, **not** a proof of probabilistic independence or a closure of W5.

## Exact local-link read conflict, six colors

Each elementary plaquette reads four unoriented fine links, including the inverse of a link as the same underlying read. In 4D, each link lies in six different plaquettes (three other axes, two sides). Distinct elementary plaquettes share at most one edge on the unwrapped lattice. Therefore the exact share-edge degree is \(4(6-1)=20\). Around any fixed edge, six plaquettes form a clique, so any universal coloring requires at least six colors.

Pair the six coordinate planes as \(01|23,\ 02|13,\ 03|12\). Two different planes in one pair use no common link direction and therefore never share a link. Within plane \(ij\), color by the parity of \(x_i+x_j\) at its least corner \(x\). Distinct same-plane plaquettes sharing a link have least corners differing by a unit translation in an active direction, so this parity separates them. Plane pair and parity give exactly six colors and attain the clique lower bound. This proof allows sharing vertices and works for the four-link elementary curvature event only. A wrapping lattice requires even periods for this periodic parity coloring and separate treatment of degenerate small tori. Additional reads (e.g. gauge transports, marked insertions or overlapping coarse constraints) change the appropriate conflict graph.

For each finite deterministic list of \(k\) witnesses, one color gives at least \(\lceil k/6\rceil\) read-disjoint members. This ratio is worst-case sharp for universal extraction by the bond clique; e.g. at a bond of residue zero, the six incidence multiplicities with stride-3 patches are \(54,54,54,81,81,81\). The proof does not assume that different plaquettes in the same color are independent.

## Conditional tail consequences

Assume uniformly in the actual normalized and conditioned law that the probability that **all** witnesses in each deterministic *fine-link-read-disjoint* list are bad is at most \(p^k\). Events on disjoint link sets can still be correlated; this product estimate needs proof under the actual law and may fail. No such law input is established here.

For an arbitrary distinct witness set of size \(k\), restriction to one color yields a joint upper bound \(p^{\lceil k/6\rceil}\). The prior witness-graph argument, with \(\Delta_w=6{,}545{,}663\) and at most 81 patches per witness, then gives a fixed root-patch bound
\[
 \Pr(|K_{\rm root}|\ge n)
 \le 31{,}104(4\Delta_w)^{k-1}p^{\lceil k/6\rceil},
 \qquad k=\lceil n/81\rceil.
\]
In particular, an exponential moment \(E[e^{A|K|}]\) is finite when \(4\Delta_w e^{81A}p^{1/6}<1\). At \(A=0\), the sufficient figures are:

| Hypothesis and counting route | Sufficient base-10 log threshold |
| --- | ---: |
| All-distinct plaquette products, even adjacent | \(\log_{10}p<-7.418014\) |
| Fine-link-read-disjoint plaquette products, optimal six-color extractor | \(\log_{10}p<-44.508082\), i.e. \(p<3.103975\times10^{-45}\) |
| Disjoint full-patch products and 256-color patch graph | \(\log_{10}p_{\rm patch}<-1010.993862\) |

These thresholds price **different assumptions**; in particular the final one uses the probability parameter of a whole patch, not a plaquette. It is not valid to infer either witness product hypothesis from the patch hypothesis by plugging their numbers into one another. The six-color route charges the patch weight via 81 patches per witness; positive \(A\) adds a penalty of \(486A/\ln 10\) to the second log threshold.

### Species-aware weights

If the read-disjoint hypothesis instead provides a product of bounds \(p_{m(w)}\) with witness multiplicity \(m(w)\in\{36,54,81\}\), choose the color class maximizing \(\sum_w -\log p_{m(w)}\). This gets at least one sixth of the total and gives the arbitrary-set upper bound \(\prod_w p_{m(w)}^{1/6}\). In the earlier exact 3-by-3 species matrix criterion, replace the artificial per-witness tree weight by \(z_m=e^{Am}p_m^{1/6}\), rather than using the worst \(m=81\) and worst \(p_m\). Existence of a positive vector \(T\) with \(NT<1\) and \(z_m/(1-(NT)_m)\le T_m\) establishes the corresponding weighted witness-animal sum by plane-tree induction. This is a sufficient event-count estimate only. The true interaction labels, support norms, conditioning, and ordered marks/restoration still have to be handled independently.

Reproduce with `python3 hit_plaquette_edge_color.py`. It exhaustively checks the period-six residue cell (covering parity and mod-3 multiplicity), the 20 neighbors, nonconflicting colors, and the six-clique.

# Conditional distinct-plaquette witness criterion for a W2 bad cluster

This is a geometric reduction, **not** an estimate under the actual normalized gauge law. Compare [the coarser disjoint-patch bound](hit_bad_patch_tail.md). Here a patch is declared bad exactly when it contains an **interior elementary plaquette** above the chosen gauge-invariant curvature cap. If badness includes marks, spectral conditions, collar curvatures, or other checks, the reduction is not automatically valid. All statements are seam-free on the unwrapped fine lattice.

## Witness incidences and graph

An oriented coordinate-plane species is represented once by its least corner (tail) and its two increasing axes, without separately counting inverse/oriented traversals. Each side-9 patch has \(6\cdot8^2\cdot9^2=31{,}104\) such plaquettes. For a given plaquette with tail residue \(r\) modulo 3, each inactive coordinate admits three patch positions. An active coordinate admits two positions if \(r_j=2\), three otherwise. So the exact number of stride-3 patches containing the witness is 36, 54 or 81. The maximum 81 is attained, so a deterministic claim that any \(n\) bad patches require more than \(\lceil n/81\rceil\) distinct witnesses is false without another constraint: one interior plaquette of maximal incidence can witness all 81 patches containing it. Those patches share that plaquette and are connected.

Define an edge between distinct witnesses when some pair of patches containing them has overlapping full collar footprints, allowing the two containing patches to be the same. The exact directed species incidence matrix (row/column order 36, 54, 81) is
\[
 N=\begin{pmatrix}
519920 & 2303640 & 2551392\\
575910 & 2544857 & 2811024\\
637848 & 2811024 & 3096791
\end{pmatrix}.
\]
The largest witness degree is \(\Delta_w=6{,}545{,}663\). These numbers count **distinct plaquettes**, not pairs of incidences.

Derivation: index the stride-3 patches by integer coordinates. At a source witness of tail \(r\) and axes \(o\), put \(m_j=1_{\{j\in o,\ r_j=2\}}\). Its possible containing indices in coordinate \(j\) are \([-2+m_j,0]\). For target tail \(3q+r'\) and mask \(m'\), a target patch at \(v\) admits \(q_j-v_j\in[0,2-m'_j]\). For full-patch overlap the relative index offsets are \([-2,2]^4\) with at most two coordinates extended one step to either extreme. Minkowski addition by the two coordinate boxes makes base coordinate widths \(w_j=9-m_j-m'_j\) and still allows at most two extreme coordinates, each with two choices. Thus the number of target indices at fixed orientation and residue is \(\sum_{S\subseteq[4],|S|\le2}2^{|S|}\prod_{j\notin S}w_j\). Sum over all target orientations and residues, subtracting the source itself once. The script checks the counts over all 486 source types and expands representative Minkowski sums explicitly.

## What probability input would suffice

Assume uniformly, under the actual normalized law after the requisite conditioning, that for **every deterministic list of \(k\) distinct interior witnesses**, the probability that all have bad curvature is at most \(p^k\). This includes adjacent plaquettes, not merely disjoint or separated ones. No assertion is made that this assumption holds; local constraints/coarse conditioning may correlate the events.

Given a connected bad patch animal, select one bad witness per patch, retaining each distinct witness once. The image is connected in the graph above and its size is at least \(\lceil n/81\rceil\) for \(n\) patches. The image of any fixed root patch supplies at least one witness from only 31,104 candidates. For a root fine site, the bound is at most \(189\cdot31{,}104=5{,}878{,}656\) candidates. Choose a connected subset of exactly \(k=\lceil n/81\rceil\) witnesses containing that root witness. Plane rooted tree encoding bounds the number of these animals per root by \((4\Delta_w)^{k-1}\). The cluster-size tail at fixed patch is therefore at most
\[
 31{,}104(4\Delta_w)^{k-1}p^k.
\]
A sufficient unweighted criterion is \(p<1/(4\Delta_w)=3.81932\ldots\times10^{-8}\), compared with the much smaller sufficient threshold derived from colors under the **weaker** disjoint-patch hypothesis. The two numerical thresholds do not compare assumptions. This also gives a finite exponential moment \(E[e^{A|K|}]\) if \(4\Delta_w p e^{81A}<1\). It controls root component size, **not** an unweighted sum over every patch animal with a given witness image. Neither formula directly pays W5 coefficient norms.

For a witness-animal union bound priced by \(e^{A\sum_w m(w)}\) over incidence multiplicities \(m(w)\in\{36,54,81\}\), use \(z_i=p e^{Ai}\). The exact species matrix provides a checkable sharper criterion: find a positive vector \(T\) with \((NT)_i<1\) and \(z_i/(1-(NT)_i)\le T_i\). Rooted plane trees (allowing repeated labels only for an upper count and charging them in that artificial tree sum) are then bounded by \(T_i\) by depth induction. This controls a weighted sum over distinct witness animals, not the coefficient of an interacting W5 activity.

**Remaining bridge.** Establish joint suppression for distinct nearby plaquettes or use a proof that explicitly counts the dependence of their events; neither marginals nor a disjoint-patch estimate proves the new input. Keep unchanged the actual marked conditional law, complete supports and labels, source factors, and hard-sector restoration. Turning the event bound into a price for a regular activity remains separate. Reproduce with `python3 hit_plaquette_witness.py`.

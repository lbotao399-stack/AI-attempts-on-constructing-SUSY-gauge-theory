# Local polylogarithmic near-flat blocks in the actual thermal overlap ensembles

This is a support fact for one early coarse scale of the original compact massless AP theory. It coexists with the strong rarity of globally subthermal flat tubes. It does not put every cell in a good chart, establish a blocked source norm or reflected margin, or control persistence across RG depths.

Use either the actual normalized original massless AP vacuum measure or the actual separately normalized fixed-resolution terminal top-source measure. In both, the checked thermal partition bounds imply
\(\mathbb P(E_W\le A V/\beta)\ge1-e^{-cV}\)
at \(\beta\asymp\log N\), for a fixed sufficiently large \(A\). Use the genuine ratio-three straight hard links at a block size \(b=3^j\) dividing the cutoff along compatible cofinal periods. Take \(b\asymp\beta^\alpha\) and \(R=\beta^\epsilon\) for fixed positive constants with \(6\alpha+\epsilon<1\).

Tile by the \(M^4=(N/b)^4\) coarse cubes and let \(E_{\mathcal B}\) be the sum of original fine Wilson plaquette deficits over its fixed-factor enlargement, which includes the boundary hard plaquettes and all original monotone paths within the tested block. The enlarged boxes have uniformly bounded overlap, so deterministically \(\sum_{\mathcal B} E_{\mathcal B}\le C E_W\). Call a box good if \(E_{\mathcal B}\le R b^4/\beta\). On the actual probability-\(1-e^{-cV}\) event at most \(C A/R\) of the coarse boxes (as a fraction) fail this condition. This argument needs no independence or fine-translation invariance of the terminal top-source law.

**Exact transport bound on the good set.** For the original straight hard link definition, the exact coarse plaquette is the ordered transport around the \(b\)-by-\(b\) square of original links. Non-Abelian lattice telescoping writes it as an ordered product of \(b^2\) conjugated actual fine plaquettes. By unitary invariance and \(\|UV-I\|\le\|U-I\|+\|V-I\|\),
\[
 \|U_{\mathrm{coarse},p}-I\|
 \le \sum_{f\text{ in the true surface}}\|U_f-I\|
 \le C b\sqrt{E_{\mathcal B}}
 \le C\beta^{3\alpha+(\epsilon-1)/2}=o(1).
\]
The bound uses the exact \(SU(2)\) chord squared \(2E_f\), not a small-angle approximation or true gauge continuity along the seam.

Likewise compare any two admissible monotone transport words with the same fine endpoints in a single coarse cube (including the true hierarchical averaging path and its axial rooted competitor if monotone). Adjacent swaps of two directions replace their transport by conjugation of one original elementary face. Sort each positive-coordinate word to its axial order. Each pair of individually labeled steps in two directions crosses at most once in such a sort; its two projected fine coordinates identify that pair, so the physical face used has no repetitions within an oriented plane of one path. There are at most \(C b^2\) swaps inside the same enlarged cell. Applying the same unitary telescope and Cauchy–Schwarz to both sort surfaces thus gives the difference of the true path transporters at most \(C b\sqrt{E_{\mathcal B}}\), with at most a factor-two multiplicity. For paths not monotone or with extra windings this sorting bound is not asserted.

Consequently at the physical logarithmic coupling both actual probability laws have a \(1-O(\beta^{-\epsilon})\) fraction of coarse boxes admitting these small native hard plaquettes and path discrepancies, high probability in the original ensembles. This is materially weaker than a uniform max-collar condition and that weakness is intentional: globally subthermal balls are exponentially rare. It does not control the arrangement of the bad boxes, the actual random field's coarse propagator, or source-weighted concentration on their complement; a propagating current path can cross bad boxes even when their density tends to zero. A true RG reentry or critical C14/B02 theorem still has to control the complete signed physical normalized sources.


### Actual terminal projection of modes confined to the bad union

Let \(S\) be the union of the bad enlarged fine boxes, so on this thermal event \(|S|\le C V/R\). At any distinct fixed physical terminal resolution of \(M_{\rm t}\) cells per side, the true terminal hard averaging \(Q_{\rm t}\) has non-overlapping cells of size \(b_{\rm t}=N/M_{\rm t}\) and coefficient \(b_{\rm t}^{-2}\) times genuine unitary adjoint root transports. For any normalized fine spinor \(v\) with tail \(\|v|_{S^c}\|\le\delta\), the exact source-compatible Cauchy–Schwarz bound is
\[
 \|Q_{\rm t} v\|\le b_{\rm t}^{-2}\sqrt{|S|}+\delta
         \le C M_{\rm t}^2 R^{-1/2}+\delta .
\]
No random phase cancellation is asserted. It holds even if the bad union is disconnected or occupies the most adversarial locations. In the exact terminal low-mode saturation formula, a zero subspace with orthonormal basis \(v_1,\ldots,v_q\) confined in this sense consequently pays an actual overlap-volume factor at most the product of these upper bounds, since the square root of the determinant of \(P_{\rm t} E_0 P_{\rm t}\) on its nonzero range is the Gram volume of the images \(Q_{\rm t}v_i\). This is not a low-mode probability or a bound on the reduced Pfaffian normalization. It identifies which fields must be controlled next: extended low modes on the good majority, and the weighted singular/residue budget of low modes localized in the bad set. Either can still dominate the true signed source in ways not controlled by the density statement.

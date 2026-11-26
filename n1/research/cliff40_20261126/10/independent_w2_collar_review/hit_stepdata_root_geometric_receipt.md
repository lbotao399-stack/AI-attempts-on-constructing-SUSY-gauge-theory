# Original StepData: rooted score-side geometry, not C15/C17 closure

This is an executable consequence of the authenticated [historical prediction trace](hit_prediction_historical_readback.md), with its actual `Patch.lean` radius \(r=(J+3)L\), rather than disjoint \(L^4\) windows. It provides a portion of the **elementary score** support invoice, not the complete normalized marked gas invoice. No milestone or score is claimed.

Let \(a_0=J+3\), \(r=a_0L\), \(m=2r+1\), \(M=m+L\). In the coarse stride-\(L\) coordinate lift, each positive coarse-bond score of orientation \(\mu\) has a safe rectangular spatial cover based at its coarse bond origin: \(M\) longitudinal sites and \(m\) transverse sites per axis. This contains the two original frame windows and their candidate connector paths. At a fixed fine site with residues \(v_j\in\{0,\ldots,L-1\}\), the number of such rectangles covering it at orientation \(\mu\) is
\[
 [2a_0+2-\mathbf1_{v_\mu\ne0}]
 \prod_{j\ne\mu}[2a_0+1-\mathbf1_{v_j\ne0}].
\]
This counts interval endpoints inclusively. Taking the maximum over residues and summing all four directions gives \(H_{\rm rect}=4(2a_0+2)(2a_0+1)^3\). On a periodic compatible torus after dedup the rectangle count is no larger and also bounded by the total number of positive coarse bonds. Counting geometric rectangles is not counting true dependencies or complete original activity labels.

For the Chebyshev ball-radius \(B\) in the existing connected-cover price, a constructive safe connected cover of the rectangle has size
\[
 C_{\rm rect}=\max(M-2B,1)\max(m-2B,1)^3.
\]
Keep the full rectangular interior after removing \(B\) sites from each side on each axis that permits it; when a dimension has length at most \(2B+1\), take one middle coordinate. All product centers form a connected set under the original max-metric adjacency, and their \(B\)-neighborhood covers the rectangle. This is an upper bound, not a minimal-cover theorem. The script checks the source geometry formulas by exact residue and interval enumeration. For \(J=0,L=3\) (arithmetic demonstration, not an asserted admitted cutoff), \(H_{\rm rect}=10{,}976\) and \(C_{\rm rect}\) is respectively \(150{,}898,4,2,1\) at \(B=0,9,10,11\).

With fixed bond directions satisfying a true uniform \(A_*=\sup_b\|\mathrm{colorMat}(A_b)\|\), the pointwise [one-score bound](hit_fixed_coarse_score.md) gives a geometric absolute score invoice
\[
 \sup_x\sum_{b:\,x\in X_b^{\rm rect}}
 e^{a_{\rm in} C_{\rm rect}}\,\|S_b\|_\infty
 \ \le\ H_{\rm rect}\,e^{a_{\rm in} C_{\rm rect}}
           \beta\,\mathrm{penalty}\,A_* .
\]
For original polynomial directions with no such \(A_*\), apply the actual anchor/recentering procedure and its separate reserve, rather than asserting this uniform version. The computation does not say this bound is small. In particular, only the **score multiplier** has this cover: the base likelihood is a product over all frame and bond masses and the coarse conditioning retains the full tagged normalizer. Bare Schur inverse reads, Pfaffian body, source/ordered contact and forced restoration have not been priced here.

## The next real supplier

Bind a single original admitted cutoff/block to the authenticated StepData instance, complete regulator, signed mass and fixed source basis. Supply the **actual same-law source-stable signed activity identity** (including denominator and complement/forced-copy rows), then give the complete original-label \(b_{i,\alpha}\), fixed supports and conflicts on positive auxiliary mark radii, especially the \(11\) row for one full Schur leg and one ordered score. This is the first missing C15 physical supplier in [#156 §7 lines 593–622](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L593-L622). A bare pointwise score bound, even with exact geometry, cannot replace it. Once one step exists, the recursive gate still requires a separately verified actual outgoing-to-next-incoming map for the same domains, physical radii, source weights and interaction envelope at the next scale and then along the claimed trajectory. Neither supplier is in this artifact.

Replay `python3 hit_stepdata_root_geometric_receipt.py`.

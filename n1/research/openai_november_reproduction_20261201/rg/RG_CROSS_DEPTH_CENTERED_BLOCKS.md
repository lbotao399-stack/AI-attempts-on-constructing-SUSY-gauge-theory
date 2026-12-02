# Coupling marked RG histories by centered block innovations

Run the coupled recursion in chronological fine-to-coarse order (decreasing \(j\)). Let the two realizations include the same native mark and revealed finer history. Write their discrepancy at a common layer as \(\Delta_j=a_j+b_j+\eta_j\); \(a_j,b_j\) are measurable in the common finer-prefix filtration, \(\|a_j\|\le L_j\|\Delta_{j+1}\|\), \(\|b_j\|_2\le B_j\), and the paired innovation obeys \(\mathbb E[\eta_j\mid\mathcal F_{j+1}]=0,\ \|\eta_j\|_2\le S_j\). The last condition requires centering under the joint finer history; separately centered original laws are not enough.

By conditional orthogonality and the \(L^2\) triangle inequality,
\[
x_j\le\sqrt{(L_jx_{j+1}+B_j)^2+S_j^2}
\le B_j+\sqrt{L_j^2x_{j+1}^2+S_j^2},\qquad x_j=\|\Delta_j\|_2.
\]
Unroll by nonexpansiveness of \(y\mapsto\sqrt{y^2+c^2}\) on \(y\ge0\):
\[
x_s\le \sum_{j=s}^{D-1}W_{s,j}B_j+
\Big(W_{s,D}^2x_D^2+\sum_{j=s}^{D-1}W_{s,j}^2S_j^2\Big)^{1/2},\qquad W_{s,j}=\prod_{s\le i<j}L_i.
\]
This needs no unproved predictability of future Jacobian products. For \(L_j=1-\gamma/(j+1)\) in the tail, \(W_{s,j}\asymp_s j^{-\gamma}\). Innovation RMS \(j^{-p}\) sums when \(p+\gamma>1/2\), and systematic bias \(j^{-q}\) when \(q+\gamma>1\). Both thresholds are sharp for the stated hypotheses: choose independent scalar signs for innovation and deterministic same-signed shifts for drift, respectively. In each case equality of exponents produces logarithmic growth of the squared fluctuation or of the bias sum. Common-shell bias and mismatch must themselves vanish at fixed shell as cutoff depth increases; an integrable uniform envelope then permits passage through the sums. A convergent trajectory still needs a common signed Ward bracket and stable determinant at the actual tuned mass. Neither the native joint centering nor those mass conditions has been proved.

If the lattice period is \(N\asymp L^D\), convergence like a power of \(D\) alone does not provide \(o(N^{-1})\). A geometric gain \(L^{-(p+\gamma)j}\) in the original normalized ratio gives convergence for \(p+\gamma>0\), but this estimate yields \(o(N^{-1})\) only for \(p+\gamma>1\). For a numerator estimate and a denominator lower bound \(cN^{-\delta}\), the sufficient strict threshold is \(p+\gamma>1+\delta\). Uniform convergence also does not locate roots when the slope vanishes: the functions \(N^{-1}(m-(-1)^N/4)\) converge uniformly to zero on any fixed bounded mass window while their exact roots alternate.

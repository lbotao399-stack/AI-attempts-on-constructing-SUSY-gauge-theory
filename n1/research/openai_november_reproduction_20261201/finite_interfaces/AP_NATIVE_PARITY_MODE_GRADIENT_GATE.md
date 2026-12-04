# A source-projected native mass-gradient gate for an odd AP signal

Use the **original** physical parity-preserving positive AP transfer \(T=T_N(m,g_N)\) at fixed prescribed \(g_N\) (and its genuine ordinary trace \(Z=\operatorname{Tr}T^N\)). Consider a corridor in bare mass on which native \(T\) is differentiable as a bounded operator on its common physical Hilbert space. This is a sufficient isolated-mode gate on the actual Ward-tracked mass, not an assumption that such modes have been found, and not a proposal to replace the Ward mass by an unrelated odd zero.

Suppose each parity sector \(s=\pm\) has a positive simple top eigenvalue \(\lambda_s\) with normalized eigenvector \(\psi_s\) and isolated spectral projection, along the proposed corridor. Put
\[
 \omega=\log(\lambda_+/\lambda_-),\quad
 p_+=\lambda_+^N/Z,\quad
 z=\langle\psi_-,O\psi_+\rangle ,
\]
where \(O\) is the original physical Hermitian odd mark including any chosen wave/source normalization and parameter-dependent contact factors. If at the **same** admissible \(m_N\) one certifies \(0\le \omega\le\ell/N\), \(p_+\ge p_*>0\), and \(|z|\ge b_*>0\), then these two ordered transitions alone give
\[
 C_O(N/3)\ \ge\ p_*b_*^2\big(e^{-\ell/3}+e^{-2\ell/3}\big).
\]
Both thermal arcs and original signed normalization remain. They also provide actual low-band mass in the positive spectral measure, so the prior transfer-time-smoothed mark retains at least its known filter factor on that band. If only \(|\omega|\le\ell/N\) is supplied the same lower bound still holds with the \(\psi_+\) thermal fraction as written.

## Branch-normalized projected slopes, not a global mass norm

Let \(\vartheta_s=\langle\psi_s,T'\psi_s\rangle/\lambda_s\), with \(T'\) the exact original bare-mass derivative. Hellmann–Feynman gives
\[
 \omega'=\vartheta_+-\vartheta_-,\qquad
 (\log p_+)'=N\!\left(\vartheta_+-Z^{-1}\operatorname{Tr}(T^{N-1}T')\right).
\]
No derivative of \(\log T\) or proof of a gap to spectral zero is needed. Exact normalization of the second expression follows from cyclicity and differentiation in trace class at the original time \(N\). Both differences cancel arbitrary common \(T\)-scalar mass response. A positive \(p_+\) may instead be certified by an upper bound \(C\) for the original \(\operatorname{Tr}(T/\lambda_+)^j\) at some integer \(j\le N\), provided \(\lambda_+\ge\lambda_-\); the positive contraction inequality then gives \(p_+\ge C^{-1}\).

For differentiating source overlap put \(Q_s=I_s-|\psi_s\rangle\langle\psi_s|\), \(A_s=Q_s T Q_s/\lambda_s\) on that complementary parity sector, and
\[
 \xi_s=Q_s T'\psi_s/\lambda_s .
\]
The isolation supplies \(0\preceq A_s\preceq a_s I\) for some certified \(a_s<1\). In the actual parallel phase gauge \(\langle\psi_s,\psi_s'\rangle=0\), differentiated eigenvalue equation gives \(\psi_s'=(I-A_s)^{-1}\xi_s\). Thus an actual mass mixing norm is the positive clock sum
\[
 \|\psi_s'\|^2=\sum_{j\ge0}(j+1)\langle\xi_s,A_s^j\xi_s\rangle .
\]
Every term is an integer power of the same physical \(T\), with the original projected mass insertion at the two ends. \(Q_s\) is essential and explicit; these are not unprojected vacuum trace measurements. The tail after \(J\) is bounded by
\[
 \|\xi_s\|^2 a_s^{J+1}\left[\frac{J+2}{1-a_s}+\frac{a_s}{(1-a_s)^2}\right].
\]
This is just the geometric derivative tail using the known projected block radius. The bracket remains an exact finite-cutoff criterion even if an a priori global \(\|T'\|\) or a global inverse spectral floor is useless. For \(1-a_s\asymp N^{-1}\), taking \(J\) of order \(N\log N\) gives polynomial reduction of the conservative tail; the required \(T^j\) here are matrix-power probes on the already defined transfer, not an assertion that every additional trace clock fits within the original \(N\)-extent two-point read.

The source derivative may keep the actual contractions, or use the bound
\[
 |z'|\le |\langle\psi_-,O'\psi_+\rangle|
         +\|\psi_-'\|\|Q_-O\psi_+\|
         +\|\psi_+'\|\|Q_+O^\dagger\psi_-\|.
\]
Only native projected source norms appear, rather than an extensive operator norm of a polynomially renormalized \(O\). All derivatives follow the same mass path and fixed physical mark. \(O'\) includes its actual contact/wave convention if these depend on mass. Integrating native bounds for these three exact branch responses propagates \(\omega,p_+,|z|\) to any candidate mass in the same certified interval. For example, if the Ward-admissible interval lies within distance \(w_N\) of a seed, a sufficient gap budget is \(N(\omega_{\rm seed}+w_N\sup|\vartheta_+-\vartheta_-|)\le\ell\), with the corresponding positive budgets for overlap and thermal fraction. If using a gap root instead, one must independently verify the original Ward tuning and determinant at that identical mass. No branch selection by sign of a local onsite mark is permitted.

The criteria require genuine native eigenspace, matrix-element and response information. The previous strict-strip screening forces failure of at least one positive uniform budget for the stated sources on that interval. The result does not give an actual tuned mass or measured odd low band, nor close any continuum gate.

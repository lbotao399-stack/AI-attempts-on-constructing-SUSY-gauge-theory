# A smooth homogeneous thermal field with a negative Wilson–Majorana Pfaffian

This gives an exact C14 obstruction at one finite volume. Use a four-dimensional
torus of side \(N=432\), periodic gauge links and spatial fermions, and periodic-time
gauge links with antiperiodic-time fermions. Take the Wilson parameter to be one and
the fermion representation to be the adjoint of \(\mathrm{SU}(2)\). Calibrate the
Majorana orientation at positive mass.

There are homogeneous noncommuting links for which the full kernel is nonsingular
and the oriented Pfaffian is strictly negative at
\[
m=-t,\qquad t=\frac{9820671690445}{10^{17}}\in(0,1/5184).
\]
Every fundamental plaquette obeys
\[
\|1-U_{\mu\nu}\|_{\mathrm{op}}<\frac{3}{20000}.
\]
The links and the plaquettes are near the identity in the fundamental
representation. The result concerns the unblocked kernel. It supplies neither a
measure estimate on negative or small Pfaffians nor a result along an asymptotic
trajectory of coupling and volume.

## Exact field and Wilson symbol

Set \(s_\mu=10^{-15}v_\mu\) and
\[
q_\mu=\frac{(1-|s_\mu|^2,2s_\mu)}{1+|s_\mu|^2},
\quad
\begin{array}{c|rrr}
\mu&v_{\mu,1}&v_{\mu,2}&v_{\mu,3}\\ \hline
0&2171562118315&0&2756480028216\\
1&4391952804799&281855173050&-2597774556302\\
2&-262701552224&-1276439014020&-400275661707\\
3&13529764763&59347174244&1191635501448
\end{array}
\]
in unit quaternions. Put \(U_{x,\mu}=q_\mu\) at every site. The script uses rational
quaternion multiplications to evaluate
\(\|1-U_{\mu\nu}\|_{\mathrm{op}}^2=2(1-\operatorname{Re}(q_\mu q_\nu q_\mu^{-1}q_\nu^{-1}))\).
The largest of the six distances is between zero and \(3/20000\), and is numerically
\(0.000142195316\). The strictly positive distance certifies noncommutation.

Write \(R_\mu=\operatorname{Ad}(q_\mu)\), \(p_\mu=\pi j_\mu/N\),
\(T_\mu=e^{ip_\mu}R_\mu\), and
\[
 A_\mu=\frac{T_\mu-T_\mu^\dagger}{2},
 \qquad W=\sum_{\mu=0}^3 \left(I-\frac{T_\mu+T_\mu^\dagger}{2}\right).
\]
Here \(j_0\) is odd and the other \(j_\mu\) are even, each modulo \(2N\). Use the chiral
blocks \(B_0=I_2\), \(B_i=-i\sigma_i\) of the upper-right gamma matrices and
\(\Gamma=\operatorname{diag}(I_2,-I_2)\). Then \(H_p=(\Gamma\otimes I_3)D_W(p,-t)\)
is the Hermitian matrix
\[
H_p=\begin{pmatrix}
 I_2\otimes(W-tI_3) & Q\\
 Q^\dagger & -I_2\otimes(W-tI_3)
\end{pmatrix},
\qquad Q=\sum_\mu B_\mu\otimes A_\mu.
\]
The spin convention fixes one chirality and the overall Pfaffian sign is calibrated
below. Multiplying the spin chirality by minus one exchanges the positive and
negative inertias and leaves the parity result unchanged.

## From inertia to the full Pfaffian

Let \(E\) on spin, site and colour be the real orthogonal skew matrix with spin
part \(\operatorname{diag}(i\sigma_2,i\sigma_2)\). Each \(B_\mu\) obeys
\((i\sigma_2)\overline{B_\mu}(i\sigma_2)^{-1}=B_\mu\). In position space the
adjoint transports and boundary signs are real, so \(H\) commutes with
\(E\) followed by complex conjugation, an antiunitary with square \(-I\).
This gives an orthonormal eigenbasis in quaternionic pairs. The matrix \(E H\)
is skew and equals \(C D_W\) for \(C=E\Gamma\).
In a symplectic unitary eigenbasis its Pfaffian, divided by \(\operatorname{pf}E\),
is the product of one real eigenvalue from each pair. Indeed the change of
basis preserves \(E\), hence has determinant one by the Pfaffian congruence
identity. The positive-mass inertia is \(n_-(H)=6N^4\), by increasing
positive mass to infinity while the Hermitian part of \(D_W\) stays positive.
It follows that the normalized sign at an invertible mass is
\[
 \operatorname{sgn}\operatorname{pf}(C D_W)
 =(-1)^{(n_-(H)-6N^4)/2}.
\]
In the Fourier basis the antiunitary exchanges \(p\) and \(-p\). The thermal
index \(j_0\) is never \(0\) or \(N\) modulo \(2N\), since \(N\) is even.
Taking \(j_0\in\{1,3,\ldots,N-1\}\) accounts for exactly one block of
each pair, giving
\[
 \operatorname{sgn}\operatorname{pf}(C D_W)
   =(-1)^{\sum_{j_0>0}(n_-(H_p)-6)}.
\]

## Excluding all but 34 blocks

For any unitary \(T_\mu\), the contribution to \(W\) is
\(\tfrac12(I-T_\mu)^\dagger(I-T_\mu)\). On the Fourier zone
\(|j_\mu|\le N\), the chord bound gives
\[
\sigma_{\min}(I-T_\mu)\ge 2|j_\mu|/N-\|R_\mu-I\|.
\]
The quaternion formula gives \(\|R_\mu-I\|=2|\operatorname{Im}q_\mu|\).
The exact squared lower bound using \(2\|\operatorname{Im}q_\mu\|_1\)
in its place exceeds \(2t\) in each direction for \(|j_\mu|\ge12\).
Such a block has \(W-tI>0\). The same is true if the sum of the
one-direction lower bounds for \(W\) exceeds \(t\). Both imply inertia
six by homotopy to positive mass, since the anti-Hermitian part of
\(D_W\) cannot create a zero where its Hermitian part is positive.

For the remaining index box, the three eigenvalues of \(R_\mu\) are
\(1,e^{i\theta_\mu},e^{-i\theta_\mu}\), with
\(\cos\theta_\mu=1-2|\operatorname{Im}q_\mu|^2>0\) and
\(|\sin\theta_\mu|=2|\operatorname{Re}q_\mu|\,|\operatorname{Im}q_\mu|\).
The minimum one-direction Wilson cost is therefore
\[
1-\max\{\cos p_\mu,\ \cos p_\mu\cos\theta_\mu+
                      |\sin p_\mu|\,|\sin\theta_\mu|\}.
\]
The replay bounds all terms from rational arithmetic. It brackets \(\pi\)
using the alternating Machin series, then evaluates sine and cosine by
alternating Taylor series and rounds onto a common rational grid.
Each of the two trigonometric components has absolute error at most
\(e=10^{-24}\). The resulting lower-bound test leaves 34 Hermitian blocks.

For each survivor let \(\widetilde H_p\) be the exact Hermitian matrix
computed with the rational phases. Each of the four contributions to
either the Wilson or off-diagonal block has error at most
\(\sqrt{2}e\), so \(\|\widetilde H_p-H_p\|\le 8\sqrt{2}e<12e\).
Elimination uses exact complex rational entries. The matrices
\(\widetilde H_p\pm 10^{-13}I\) have the same computed inertia and
nonzero pivots, proving nonsingularity and that inertia for \(H_p\).
One block, at \(j=(1,2,0,0)\), has negative inertia five. Each of the
other 33 has negative inertia six. This makes the full normalized
Pfaffian negative.

The strict sign persists on an open neighborhood in the original
compact link space with strictly positive Haar measure at this finite
volume. The counterexample therefore applies to any pointwise
positivity claim allowing this curvature and mass window. It leaves
the C14 probability and source bounds on these neighborhoods open.
The low-mode tests in the [defect reduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b8aad8f5efdb52d48aed070e69dc8ea422973635/n1/research/stage45_wilson_defect_modes_20261128/defect_island_elimination.md)
remain relevant independently of this deterministic sign example.

Run the exact certificate with

```sh
python3 -I -B verify_homogeneous_sign.py
```

# R172: actual weak-curvature AP/P Wilson fields defeat a uniform relative mass tangent

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana.
Parent 819da2414083d24bdc9bfaa2db5f4513d02b82bc. Native oriented lane
derived the witness; root checked the original stencil and independently
replayed exact matrices. This is a deterministic failure of the
*pointwise mass-tangent shortcut*, not a failure of the Wilson route,
a Pfaffian sign theorem, an annealed H4 counterexample or a mass tuning.

Let L_j be the real so(3) generator \(L_j c=e_j\times c\).
On a periodic spatial box and thermal AP temporal side N≥2 impose
constant adjoint fields \(R_1=e^{\theta L_1}, R_2=e^{\theta L_2},
R_3=I, R_4=e^{(\pi/N)L_3}\), all lifted to constant SU(2)
link rotations in the original action. For \(c=e_1+i e_2\),
\(L_1 c=i e_3,\ L_2 c=-e_3,\ L_3 c=-i c\).
Use zero spatial momenta and the allowed AP momentum \(p_4=\pi/N\).
Then the adjoint temporal phase of c cancels the Fourier phase,
so both its temporal Wilson and derivative terms vanish. The
spatial Wilson term on c is
\[
 W_1+W_2=(1-\cos\theta)\operatorname{diag}(1,1,2)
\]
as a color matrix, with eigenvalue \(1-\cos\theta\) on c.
The spatial derivative term acts on a spinor times c by a
common signed multiple of
\(\sin\theta(i\gamma_1-\gamma_2)\) times \(e_3\).
Any spinor in the eigenspace \(\gamma_1\gamma_2 a=i a\) annihilates
that term, since \(\gamma_2 a=i\gamma_1 a\).
This subspace commutes with γ5 and contains unit eigenvectors of
both chiralities; for example with
\(\gamma_j=\begin{psmallmatrix}0&-i\sigma_j\\i\sigma_j&0\end{psmallmatrix}\),
\(\gamma_4=\begin{psmallmatrix}0&I\\ I&0\end{psmallmatrix}\),
it is spanned by the first and third coordinate spinors.

Thus on these normalized actual Wilson Fourier modes
\[
     D\psi=(m+1-\cos\theta)\psi,\qquad
     H\psi=\pm(m+1-\cos\theta)\psi,\qquad
     |\langle\psi,(\partial_m H)\psi\rangle|=1.
\]
For any fixed m in (-2,0), choose \(\cos\theta=1+m-\epsilon\)
with ε arbitrarily small of either sign. This produces arbitrarily
small nonzero \(|\lambda|=|\epsilon|\) at the *same* negative mass
while the original homogeneous mass tangent remains one. At
m=-b/β with fixed b>0 and β large, θ=O(β^-1/2) near the
crossing. The purely spatial nontrivial commutator plaquette
has chord O(θ²) and mixed time-space chords O(θ/N), by the
smooth matrix commutator bound for these constant near-identity
SU(2) lifts. Consequently even small curvature and
pointwise strong staple sizes do not imply a uniform
\(|\langle\psi,\partial_m H\psi\rangle|\lesssim|\lambda|\).
The opposite color and temporal frequency give conjugate
counterparts; no statement about how many additional modes
can vanish, Pfaffian orientation, or probability of these fields
is required.

This explicitly warns against using a uniformly relative
*bare mass* direction to pay the normalized critical even
angular correction; it does not obstruct a particular shear
tangent, an averaged/source-specific bound, or tuning
the physical renormalized mass. The surviving issue is how
these configurations are weighted in the actual normalized law.

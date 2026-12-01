# Negative original Wilson–Majorana Pfaffian at the logarithmic pole scale in zero center flux

This constructs original periodic fundamental \(SU(2)\) link fields
with the original antiperiodic temporal gluino seam. Along a cofinal
\(3\mid N\) logarithmic sequence, at **any prescribed** coefficient
\(b>0\), including the candidate \(b_{\rm pole}\), the oriented
adjoint Wilson–Majorana Pfaffian at \(m_N=-b/\beta_N\) is strictly
negative on an open set. All fundamental plaquette half-traces tend
uniformly to \(+1\), not merely in absolute value, with maximal defect
\(O(\beta_N^{-2})\). The original Wilson matrix is invertible there
with a gap of order \(\beta_N^{-1}\). Thus neither zero center flux
nor these smooth plaquette/gap conditions imply positive orientation
at the near-pole mass, even together. This is pointwise and yields
an open sign sector, not an estimate of its aggregate measure
relative to signed \(Z_N\).

## 1. A uniform split of the degree-two magnetic zero-mode doublet

Use a unit two-torus with charged curvature \(B_0=4\pi\), i.e.
Chern degree 2. This charged line is the square of the fundamental
degree-one line. All flat twists \((\phi_x,\phi_y)\) are allowed.
In Landau gauge take
\[
 \psi(x+1,y)=e^{i\phi_x+iB_0 y}\psi(x,y),\qquad
 \psi(x,y+1)=e^{i\phi_y}\psi(x,y),
\]
with connection \(\nabla_y=\partial_y-i B_0 x\).
The kernel of the magnetic two-dimensional Dirac operator consists
of a chiral doublet. In a definite chirality, use the zero-mode
coefficients
\[
 \sum_{j\in\mathbb Z}c_j e^{i(2\pi j+\phi_y)y}
     \exp[-B_0(x-(2\pi j+\phi_y)/B_0)^2/2],
 \qquad c_{j+2}=e^{i\phi_x}c_j .
\]
The Gaussian ODE gives all zero modes in this chirality; the opposite
chirality instead gives growing Gaussians and no square-integrable
sections. The two residue classes are orthogonal by \(y\) integration
and have identical norm by translating the full Gaussian sum to the
real line. Let \(P_0\) be this kernel projection.
For \(Z=\operatorname{diag}(1,-1)\),
\(Y=\left(\begin{smallmatrix}0&e^{-i\phi_x}\\1&0\end{smallmatrix}\right)\),
and \(\widetilde Y=e^{i\phi_x/2}Y\), the exact compressed multiplication
operators are
\[
\begin{aligned}
 P_0 e^{2\pi i x} P_0 &= e^{-\pi/4}e^{i\phi_y/2} Z,\\
 P_0 e^{2\pi i y} P_0 &= e^{-\pi/4}Y,\\
 P_0 e^{2\pi i(x+y)} P_0 &= i\,e^{-\pi/2} e^{i\phi_y/2}Y Z.
\end{aligned}
\]
For the first formula the displacement is zero, and the Gaussian
Fourier mean has phase at the center \(j/2+\phi_y/(4\pi)\).
For the second, the two centers are separated by \(1/2\); completing
the square supplies the overlap \(e^{-\pi/4}\), and the change from
residue 1 to residue 0 supplies \(e^{-i\phi_x}\). For the third
the Fourier phase is at their midpoint, adding \(i\) relative
to the starting center, and both Gaussian factors multiply.
The spin factor is a fixed common chiral vector.

Define the real, zero-average smooth function
\[
 f=e^{\pi/4}(\cos 2\pi x+\cos 2\pi y)
                       +e^{\pi/2}\cos 2\pi(x+y).
\]
Its compression is the sum of the three mutually anticommuting
Hermitian involutions \(Z,\widetilde Y,i\widetilde YZ\) with
coefficients \(\cos(\phi_y/2),\cos(\phi_x/2),
\cos((\phi_y-\phi_x)/2)\) respectively. Hence its eigenvalues
are \(\pm v\) with \(\sqrt3/2\le v\le\sqrt3\) **uniformly in
both flat twists**. In fact
\[
 \cos^2 x+\cos^2 y+\cos^2(x-y)=
 \tfrac34+\tfrac14|1+e^{2ix}+e^{2iy}|^2.
\]

Perturb the curvature on each unit two-cell to \(B_\epsilon
=4\pi+\epsilon f\), with fixed sufficiently small \(\epsilon>0\).
An actual smooth connection is obtained by adding a periodic
one-form with exterior derivative \(\epsilon f\,dx\,dy\)
(available because \(f\) has zero mean). Keep the same underlying
degree-two line; at the level of the fundamental connection
use exactly half the local curvature and the degree-one transition
functions. The continuum kernel on each perturbed cell has
two modes of the same chirality. One can see this from its index
and the opposite chirality Pauli form for \(B_\epsilon>0\);
alternatively its gapped cluster at \(\epsilon=0\) persists
and index keeps the two same-chirality modes at zero.
Uniformity in twists follows by compactness, since the
unperturbed zero eigenspace has constant dimension and its
orthogonal complement has positive spectral separation at
each twist. The norm of the perturbation of the projection is
\(O(\epsilon)\) uniformly, by the bounded connection perturbation
and the spectral resolvent. Use a near-identity unitary to compare
the two kernel spaces. Because the constant \(4\pi\) is scalar,
\[
 P_\epsilon B_\epsilon P_\epsilon
      = 4\pi I+\epsilon(P_0 f P_0+O(\epsilon))
\]
in those transported kernel coordinates. Therefore, for \(\epsilon\)
small, the two eigenvalues are \(4\pi-\epsilon v_-\) and
\(4\pi+\epsilon v_+\), with both \(v_\pm\in[4/5,9/5]\),
uniformly in the twists. Exact equality of the two \(v_\pm\)
is not required.

## 2. Wilson displacement and one crossing on every Bloch cell

In four dimensions use the product connection on the two planes
\(01\) and \(23\), with the same \(\epsilon\). The charged continuum
Dirac operator has four zero modes, the tensor product of the two
chiral magnetic doublets. All four have the same four-dimensional
chirality \(\sigma=\pm1\). The complementary gap is uniform in the
four flat twists by the product Dirac-square identity. The charged
Wilson addition on a mesh \(h\) is
\(\frac{h^2}{2}\sum_\mu\nabla_\mu^*\nabla_\mu\) at first nonzero
order. On the continuum kernel the two-dimensional Pauli equation
identifies \(\sum_{\mu\in{\rm plane}}\nabla_\mu^*\nabla_\mu\)
with the multiplication \(B_\epsilon\) after projection.
So its four effective displacement eigenvalues are the four
pairwise sums of half the projected field strengths above.
The lowest one is at most \(4\pi-\frac45\epsilon\).
Each mixed one is at least \(4\pi-\frac12\epsilon\),
and the upper one is larger. In particular
\[
 \mu=4\pi-\tfrac23\epsilon
\]
strictly separates the lowest from the other three, with a
fixed positive \(O(\epsilon)\) margin at *all* flat twists.

### Why the first-order Wilson expansion controls finite actual eigenvalues

Take the link matrices to be the exact parallel transports of
the smooth line on the \(\ell^4\) cell, \(h=1/\ell\); do not replace
Wilson shifts by the continuum differential operator at finite
\(\ell\). All statements below are uniform in the flat twists,
implemented either by boundary conditions or by bounded smooth
flat connections in the unit cell. Let \(\mathcal H_h=h^{-1}
\gamma_5D_{W,h}(-\mu' h^2)\), for \(\mu'\) in a fixed compact
interval containing \(0,\mu\), and \(\mathcal H_c=\gamma_5\slashed\nabla\).
On smooth sections sampled at sites in the same local
trivializations, the covariant shift Taylor formula gives
\[
 \mathcal H_h u=\mathcal H_c u+
 h\,\gamma_5(\tfrac12\nabla^*\nabla-\mu')u+O(h^2)
\]
in the discrete volume norm. Here the central first derivative has
error of order \(h^2\) in \(\mathcal H_h\), while the central scalar
Wilson difference produces the stated \(h/2\) term.
For absence of lattice eigenvectors not approximating continuum low
modes, write \(D=W+A\), \(A=\sum_\mu\gamma_\mu(\mathcal T_\mu-
\mathcal T_\mu^\dagger)/2\), \(W=\sum_\mu[1-(\mathcal T_\mu+
\mathcal T_\mu^\dagger)/2]\). Distinct shift commutators have
operator norm \(O(h^2)\): a smooth parallel-transport plaquette
holonomy differs from identity by \(O(h^2)\), also across a
transition because the seam phases implement the same bundle.
The same-axis scalar identity is \(W_\mu^2-A_\mu^2=2W_\mu\)
for \(A_\mu=(\mathcal T_\mu-\mathcal T_\mu^\dagger)/2\).
For distinct axes write each \(W_\mu=Q_\mu^\dagger Q_\mu/2\);
commuting \(Q_\nu^\dagger\) across \(Q_\mu^\dagger Q_\mu\) costs
\(O(h^2)\) and leaves a positive ordered sandwich. The remaining
distinct Clifford and \(W,A\) commutators also cost \(O(h^2)\).
Adding a bounded \(-\mu'h^2\) gives, uniformly,
\[
 D_{W,h}^\dagger D_{W,h}\succeq (2-O(h^2))W-C h^2 I .
\]
Thus bounded eigenvectors of \(\mathcal H_h\) have uniformly bounded
discrete covariant first differences divided by h. On a fixed
finite smooth chart cover, replace covariant differences by ordinary
ones at bounded cost after a partition of unity. Multilinear
interpolation of these local arrays is uniformly bounded in
\(H^1\), and differs from the sitewise-constant interpolation by
\(O(h)\) in \(L^2\). It is therefore precompact in \(L^2\) by Rellich.
The smooth transition functions match the local limits and the
discrete norm converges. Testing against smooth sampled sections
and using selfadjointness plus the preceding Taylor formula
identifies each bounded eigenpair limit with an actual continuum
eigenpair. The argument allows twisting phases tending to a limit
by placing their difference in a smooth constant flat connection.
Consequently the low isolated cluster has *at most* four vectors
uniformly once h is small, by taking orthonormal limits. It has
at least four by sampling the four continuum modes as approximate
kernel vectors and using the spectral theorem.

For its first displacement coefficients, put
\(Q=1-P_\epsilon\) for the four-dimensional kernel complement and
\(V=\gamma_5(\nabla^*\nabla/2-\mu')\). For each continuum kernel
vector \(u\), correct its sampling by the smooth section
\(-h(\mathcal H_c|_Q)^{-1}QVu\). Elliptic regularity and the
uniform complementary gap give uniformly bounded smooth norms
(with fixed finite derivative order) of these vectors and their
corrections. The Taylor error shows their image under
\(\mathcal H_h\) equals the sampling of \(h P_\epsilon V u\)
up to \(O(h^2)\) in the volume norm. Corrections preserve the
Gram matrix up to \(O(h)\); projecting them into the actual
four-vector cluster changes their norm by \(O(h)\), or \(O(h^2)\)
for approximate first-order eigenvectors with the complementary
gap. Thus the four **dimensionless** original Hermitian Wilson
eigenvalues in this cluster are
\[
 h^2\,\sigma(\ell_j-\mu')+O(h^3)
\]
where \(\ell_j\) are precisely the four Wilson displacement
eigenvalues specified above. No other eigenvalue is within
the separate dimensionless \(ch\) gap. This is enough to compare
the determinant signs at \(\mu'=0,\mu\); counting a path of
intermediate degenerate zeroes is not needed.
Because just one \(\ell_j-\mu\) has sign opposite to \(\ell_j\),
the real charged Dirac determinant changes sign on every
Bloch twist and is bounded away from zero in spectral
gap by \(c_\epsilon h^2\) at the endpoint.

## 3. Original periodic links, AP seam, and orientation

For a cell \(\ell^4\), discretize the **fundamental** degree-one
connections in each of the two planes, diagonally embedded as
\(U=\operatorname{diag}(u,\bar u)\in SU(2)\). As lattice data
the links are single-valued independent choices on edges of
the cell torus; the smooth bundle transitions simply supply
the ordinary boundary link phases. Integer fundamental flux
means the plaquette at the transition overlap has the same
small smooth curvature holonomy, with **no central minus sign**.
The charged adjoint line uses \(u^2\) and is precisely the
degree-two connection used above. Its conjugate is the other
charged line and the neutral adjoint line is free.

Repeat the identical periodic link cell \(M\) times in each
direction, \(N=\ell M\). In the full original AP/P spin structure
the ordinary finite Bloch transform divides the charged Wilson
matrix into \(M^4\) independently twisted \(\ell^4\) cells,
with phases satisfying \(e^{iM\phi_0}=-1\) and
\(e^{iM\phi_i}=1\) on the spatial axes. The previous result
is uniform over exactly these phases. Relative to \(m=0\)
each charged determinant therefore changes sign for each of
the \(M^4\) blocks. In the fixed complex color basis for the
original real adjoint Majorana form, the charged \(+,-\) block
of \(CD_W\) is skew off-diagonal
\(\left(\begin{smallmatrix}0&A\\-A^T&0\end{smallmatrix}\right)\),
with \(A\) equal, up to a constant charge/ordering factor, to
\(CD_+\). Its Pfaffian is an orientation constant times
\(\det D_+\), **not** \((\det D_+)^2\).
The neutral sector has the free AP lattice fermion and no
zero on this small negative real mass interval: the
principal free eigenvalue can vanish only when all momentum
sines vanish and \(m=-2k\), while a length-N AP seam excludes
all-zero momentum. Its Pfaffian sign stays fixed.
At \(m=0\) the complete original orientation is positive
by continuation from positive mass (the charged Wilson
form is strictly accretive since the fixed smooth nonzero
plaquettes exclude any covariantly constant charged vector;
the neutral AP sector is invertible).
Thus for **odd \(M\)** the full original Pfaffian sign at
\(m=-\mu/\ell^2\) is negative. The quantitative singular gap
of the charged block is at least \(c_\epsilon/\ell^2\).
At that negative mass the free AP neutral gap is at least a
constant times \(\ell^{-2}\) as well: the free denominator
is \((m+W)^2+\sum\sin^2 p\); near zero momentum, either
\(W\le |m|/2\) or the spin-sine term is at least \(c|m|\);
away from zero the other Wilson corners have \(W\ge c>0\).

Finally fix \(K>0\), any \(b>0\), and let \(\ell\to\infty\).
Choose \(M_\ell\) odd and divisible by 3, rounding
\(\ell^{-1}\exp[(Kb/(4\mu))\ell^2]\) to the nearest
such integer. Then \(3\mid N\),
\(\beta_N=(4/K)\log N\), and \(b\ell^2/\beta_N\to\mu\).
The determinant and singular gap comparisons persist at exactly
\(m_N=-b/\beta_N\) because the first-root separation is strict
and the finite quasimode estimates are uniform in the scaled
mass. All fundamental trace defects are \(O(h^4)=O(\beta_N^{-2})\),
with positive half-traces; hence the center cocycle is trivial.
Each finite field has an open neighborhood of the same sign and
comparable gap by continuity. No phase or sign weight has been
replaced. A proof that these neighborhoods or other negative
sets have appreciable integrated mass relative to signed \(Z\)
would be a separate result.

The companion exact checks cover the Hermitian Pauli matrices, the
Laurent-polynomial identity behind the uniform twist lower bound,
all 16 corners of the Wilson displacement interval, the AP Bloch
phase/multiplicity, and the actual fundamental integer transition
(the corner plaquette has the same small phase; the charge line
has double flux). The smooth spectral expansion is the analytical
argument above, not a numerical inferral from these algebraic
checks. For prescribed \(b<b_{\rm pole}\) these open configurations
are consistent with integrated strict-subpole suppression; they
are pointwise obstructions, not volume-typical lower bounds.

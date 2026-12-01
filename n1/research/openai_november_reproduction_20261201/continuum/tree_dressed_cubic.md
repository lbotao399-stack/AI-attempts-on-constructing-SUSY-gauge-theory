# Spatial Wilson-tree cubic: flat overlap versus native electric-mark cost

A cubic built from independently smeared, tree-parallel-transported
Majorana rows gains order-one spectral weight in the flat free physical
window. In the native interacting electric frame its link-derivative
squares obey a pointwise operator lower bound proportional to the mean
tree distance of the smearing law. This obstructs a proof by small
separate electric marks for this dressing, not a physical odd overlap.

## Exact finite-cutoff probe

Choose a deterministic spatial spanning tree with root \(o\) on one
time slice. Write \(R_x(U)\in SO(3)\) for adjoint transport from \(x\)
to \(o\) along the tree, and \(\gamma_{x,a}\) for one real canonical
Majorana spin row, with
\(\{\gamma_{x,a},\gamma_{y,b}\}=2\delta_{xy}\delta_{ab}\).
For deterministic real \(f\) with \(\sum_x f_x^2=1\), set
\[
 \Gamma_a=\sum_x f_x (R_x\gamma_x)_a,\qquad
 W=i\Gamma_1\Gamma_2\Gamma_3 .
\]
The \(\Gamma_a\) are orthonormal CAR rows at every \(U\) and
transform by a common proper rotation at the root. Thus \(W\) is a
self-adjoint gauge-invariant odd unitary, preserving the native Gauss
subspace. It is spatially nonlocal; continuum localization and
renormalization of its dressing would be separate issues.

At \(U=1\), the constant choice \(f_x=N^{-3/2}\) makes each row a
normalized zero-momentum Majorana. In the flat canonical transfer
choose this row as \(b_{0,a}+b_{0,a}^\dagger\), up to phase and the
uniform particle-hole convention for negative mass. There is a
vacuum-to-color-singlet-zero-mode-triple element of modulus one,
with gap \(3|\log(1+m)|\). For \(m=\mu/N\) the incoming flat AP
vacuum probability is bounded below by the bounded free excitation
partition, including with the global singlet projection. Thus the
flat physical-window weight is bounded below for \(L>3|\mu|\)
without the \(N^3\) amplitude normalization of the onsite-product
smear. At the logarithmic negative bare mass the constant smear
has no flat gap of magnitude less than \(|\log(1+m)|\), since any
transition flips one zero-mode occupancy in each of the three
colors. This is not an interacting tuned overlap.

## Link derivative identity in the original electric frame

For a tree edge \(e\), let \(w=w_e\) be the \(f_x^2\) mass in
the downstream component when the edge is cut. A link variation
rotates every downstream color row about the same conjugated
axis at the root and leaves the upstream rows fixed. The three
native left-invariant derivative axes therefore differ from the
root axes by an orthogonal change, which preserves their sum of
operator squares. Use generators normalized to adjoint Casimir 2.

For \(0<w<1\), write
\(\Gamma_a=\sqrt{1-w}\,\alpha_a+\sqrt w\,\beta_a\)
in terms of normalized upstream/downstream CAR rows, and take
\(\eta_a=-\sqrt w\,\alpha_a+\sqrt{1-w}\,\beta_a\).
These are six orthogonal CAR generators. Set \(s=\sqrt{w(1-w)}\).
An axis \(j\) rotation has a common component \(wJ_j\Gamma\), which
does not vary the top product, and a mixed component \(sJ_j\eta\).
For \(J_3(z_1,z_2,z_3)=(z_2,-z_1,0)\), the exact derivative is
\[
 D_{e,3}W=is(\eta_2\Gamma_2+\eta_1\Gamma_1)\Gamma_3
          =s(F_1+F_2)\Gamma_3,\qquad F_a=i\eta_a\Gamma_a .
\]
The \(F_a\) are commuting self-adjoint involutions and \(F_1,F_2\)
commute with \(\Gamma_3\); the other two axes give cyclic copies.
Hence
\[
 \sum_{j=1}^3(D_{e,j}W)^2
  =w(1-w)\,[6+2(F_1F_2+F_2F_3+F_3F_1)].
\]
The eigenvalues on the full Fock space are \(4w(1-w)\) and
\(12w(1-w)\). For \(w=0,1\) the cost vanishes by invariance;
off-tree links have zero cost. The square sum is gauge invariant,
even though its individual differentiated rows need not preserve
the Gauss subspace, so the bounds restrict to that subspace.
Its normalized full Fock matrix trace is \(6w(1-w)\).

For independent \(Y,Z\) of law \(f_x^2\), edge \(e\) separates
them with probability \(2w_e(1-w_e)\). Therefore
\[
 \sum_{e,j}(D_{e,j}W)^2
 \ \ge\ 2\,\mathbb E[d_{\rm tree}(Y,Z)]\,\mathbf 1
 \ \ge\ 2\,\mathbb E[d_{\rm lat}(Y,Z)]\,\mathbf 1.
\]
The corresponding upper bound is \(6\mathbb E[d_{\rm tree}]\).
For a constant smear on an even periodic \(N^3\) torus the last
distance expectation is \(3N/4\), incurring a mark-square lower
of \(3N/2\) for every deterministic tree. The bound also holds
for the normalized same-slice insertion with the **original**
signed AP partition \(\operatorname{Tr}(X^N)\), by positivity of
the canonical transfer trace, not pointwise positivity of the
fieldwise Pfaffian.

More generally, the flat vacuum-to-zero-mode-triple matrix
element is \((N^{-3/2}\sum_x f_x)^3\) in modulus up to an overall
phase. If its modulus stays bounded below, then
\(\sum_x |f_x|\ge a N^{3/2}\) for fixed \(a>0\).
Choose a radius \(r=c(a)N\) so that every \(r\)-ball has at most
\(a^2N^3/4\) sites at sufficiently large \(N\). By Cauchy–Schwarz,
for every center the \(\ell^1\) mass inside its ball is at most
\(a N^{3/2}/2\); the complement consequently has \(f_x^2\) mass
at least \(a^2/4\). Conditioning on \(Y\) gives
\(\mathbb E[d_{\rm lat}(Y,Z)]\ge ra^2/4\).
Thus any smear with a nonvanishing flat zero-mode-triple overlap,
not only the constant one, has linear electric-mark cost in
this deterministic single-tree class.

The lower bound concerns only these explicit operator derivative
squares. Acting by an electric generator on \(W\psi\) also
differentiates \(\psi\), with possible cross terms. There is no
derived lower bound on the full transfer-gap distribution and no
exclusion of averaged dressings with cancellations. In particular
the construction gives neither an interacting low-band overlap
on the tuned trajectory nor X3 closure.

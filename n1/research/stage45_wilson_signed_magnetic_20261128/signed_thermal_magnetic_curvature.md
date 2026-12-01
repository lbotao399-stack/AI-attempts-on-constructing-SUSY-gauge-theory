# Signed spatial-curvature marks at multiple thermal times

Use the original compact thermal Wilson–Majorana regulator, with
\(\beta=4/g^2\ge1\) and \(|m|\le1/2592\). Let \(V_s\) be the spatial slice
volume and \(N_t\ge2\) the time period. Use the canonical physical Hilbert
space and the exact slice source map of the [thermal transfer proof][transfer].
The single-slice magnetic mean, lower-tail and entropy estimates are
already available in [PR 97][prior]. Here the same signed normalization
controls ordered products of arbitrarily many separately marked slices.
It also gives \(g\) per magnetic clover in a class of lattice-normalized
spatially smoothed source rows.

## Exact marked product bound

Let \(K\) be the positive temporal convolution, \(F_m\) its full canonical
one-slice Fock density, and \(S_{\rm sp}\) the sum of the spatial Wilson
plaquette prices on one slice. Denote
\[
 D=e^{-\beta S_{\rm sp}}F_m,\qquad
 X=D^{1/2}K^{1/2},\qquad T=X^\dagger X,\qquad Z=\operatorname{Tr}T^{N_t}.
\]
Operators are restricted to the physical invariant space. The actual
one-slice scalar mark \(h\ge0\) acts by multiplication with \(h(U)\).
The replicated partition, using that mark on every slice, is
\[
 T_h=X^\dagger hX,\qquad Z[h]=\operatorname{Tr}T_h^{N_t}.
\]
All source-independent measure and transfer factors are unchanged.
For a bounded gauge-invariant Fock-valued multiplication insertion \(A(U)\), use the
[exact half-density normalization][source] and suppose
\(\|A(U)\|\le h(U)\) for such a scalar mark. In particular a coincident
polynomial is mapped as a whole including its contacts.
Its corresponding marked operator is \(T_A=X^\dagger AX\).
With the bounded contraction \(B=h^{-1/2}Ah^{-1/2}\), chosen zero
where \(h=0\), this factors as
\[
 T_A=(h^{1/2}X)^\dagger B(h^{1/2}X),\qquad
 \|T_A\|_{N_t}\le\|h^{1/2}X\|_{2N_t}^{\,2}=Z[h]^{1/N_t}.
\]
Here and below the norms are Schatten norms. This uses the exact
polarization of the canonical one-slice insertion, and works for odd
or complex sources and their fixed graded ordering.

For marks \(A_j\) at \(r\) distinct time slices, \(1\le r\le N_t\), insert
\(T_{A_j}\) at those positions of the product with \(T\) at every other
position. Hölder with \(N_t\) factors on the same physical space gives
\[
 \left|\langle A_1\cdots A_r\rangle_{\rm phys}\right|
 \le \prod_{j=1}^r\left(\frac{Z[h_j]}{Z}\right)^{1/N_t}.
 \tag{1}
\]
The product is the exact normalized signed expectation in thermal time order.
Scalar one-slice marginals are positive since \(\operatorname{Tr}T_h
T^{N_t-1}\ge0\) for \(h\ge0\). Equation (1) applies to multi-slice words
without needing an interpretation of those signed words as probabilities.

## Replicated bounds for large spatial action

Let \(h_u=1_{\{S_{\rm sp}\ge uV_s\}}\). It is bounded above by
\(e^{-\beta uV_s/2}e^{\beta S_{\rm sp}/2}\) as a multiplication operator.
Inserting the latter exponential changes the spatial stiffness on the
marked slice to \(\beta/2\) while keeping all temporal plaquettes at \(\beta\).
For every \(b\ge0\), let \(Z_m(\beta,b)\) be the signed physical partition
with coefficient \(b\) for all spatial plaquettes. Loewner monotonicity
of the positive marks and scalar eigenvalue min–max imply
\[
 \left(\frac{Z[h_u]}{Z}\right)^{1/N_t}
 \le \min\left\{1,e^{-\beta uV_s/2}
   \left(\frac{Z_m(\beta,\beta/2)}{Z_m(\beta,\beta)}\right)^{1/N_t}\right\}.
 \tag{2}
\]
The pressure comparison of [PR 97, section 1][prior] bounds \(Z_m\)
above and below by the corresponding pure-gauge partition times
\(e^{\pm C V_sN_t}\), for each choice of the spatial weights. Its upper
bound is the pointwise Pfaffian norm. Its lower bound uses the positive
Fock transfer compressed to the invariant vacuum copy of the pure-gauge
space. The same proof holds at the anisotropic positive couplings here.
Section 3 of that proof compares the pure-gauge partition with one plane
coefficient halved, costing at most \(2^{3V_sN_t/2}\) by the one-link
character multiplier inequality. The other positive plane coefficients
may be held fixed since the positive auxiliary gauge transfer weights
are identical on both sides. Halve the three spatial orientations one
at a time to obtain \(Z_m(\beta,\beta/2)/Z_m(\beta,\beta)\le e^{C V_sN_t}\).
In particular,
\[
 \left(\frac{Z[h_u]}{Z}\right)^{1/N_t}
 \le \min\{1,\exp[(C-\beta u/2)V_s]\}.
 \tag{3}
\]
Combining (1) and (3) gives a volume-exponential absolute signed bound
at any collection of marked times. It also applies with original
fermionic insertions restricted to those events and bounded pointwise
by a stated multiple of \(h_u\).

## Curvature factors in separated magnetic source rows

Let \(f(x)\) be a spinor row on one spatial slice. Contract it with the
original magnetic clover and gluino at that slice,
\(\sum_{x,a} f(x) M_{\rm sp} F^{\rm cl,a}_{ij}(x)\psi^a(x)\), where
\(M_{\rm sp}\) is any fixed spin matrix and \(i,j\) are spatial.
This is a gauge singlet. The canonical anticommutation norm and
the volume-uniform half-density source bound give
\[
 \|A_f(U)\|^2
 \le C\sum_x |f(x)|^2 |F_{ij}^{\rm cl}(x,U)|^2
 \le C'\|f\|_\infty^2 S_{\rm sp}(U).
\]
The last inequality is the four-leaf compact clover bound and the
bounded multiplicity of a spatial plaquette in the clovers.
If \(\sqrt{V_s}\|f\|_\infty\le C_f\), then
\(\|A_f(U)\|\le C C_f (S_{\rm sp}(U)/V_s)^{1/2}\).
This includes the usual lattice-normalized rows \(a^{3/2} f_*(ax)\)
for bounded smooth spatial profiles on a fixed physical torus.

More generally let an exact same-slice insertion obey
\(\|A(U)\|\le H (S_{\rm sp}(U)/V_s)^{d/2}\) for \(d>0\).
Use the layer identity for the scalar power and triangle inequality
in the normalized Schatten norm:
\[
 \frac{\|T_A\|_{N_t}}{Z^{1/N_t}}
 \le
 H\frac d2\int_0^\infty u^{d/2-1}
       \frac{\|T_{h_u}\|_{N_t}}{Z^{1/N_t}}\,du
 \le C_d\,H\,\beta^{-d/2}.
 \tag{4}
\]
For the last inequality use (3), split at \(u=c_*/\beta\) for a
fixed \(c_*>2C\), and substitute \(y=\beta u\) into the integrable
tail. Thus \(C_d\) is independent of \(\beta,V_s,N_t,m\). Using
(4) in the ordered product proves a factor \(g^{\sum_j d_j}\)
for any finite collection of distinct insertion times.
The smoothed linear magnetic row above has \(d=1\).
The general statement requires the pointwise bound on the
actual coincident normalized operator when sources share a time.

The estimate is in the original lattice curvature units.
The physical \(a^{-2}\) rescaling of each clover and the electric
clover terms of the physical Ward determinant require additional
estimates.

[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c409b8fa5bf52ef2bbd29daca1b1a30074f4010b/n1/research/wilson_signed_magnetic_contact/README.md

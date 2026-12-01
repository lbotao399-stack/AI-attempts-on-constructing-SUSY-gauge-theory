# Deterministic Wilson low-window bounds by covariant heat smoothing

Keep the original thermal Wilson–Majorana lattice and color and
spin multiplicities. Write \(D_W(m,U)=m+W(U)+K(U)\), where
\(W\) is the positive Wilson Laplacian and \(K^\dagger=-K\).
Set \(H=\gamma_5D_W\) and let \(P\) be its spectral projection
on \(|\lambda|\le\omega\). On any compact link configuration,
\[
                   P W P\preceq(\omega-m)P .                \tag{1}
\]
Indeed every \(\psi\in\operatorname{ran}P\) has
\(\|D_W\psi\|=\|H\psi\|\le\omega\|\psi\|\). Taking the real
part of its quadratic form gives (1). If \(\omega<m\) the
window is empty. For \(m\le\omega\) put \(E=\omega-m\).
The min–max principle gives
\[
 \operatorname{rank}P \le \operatorname{Tr}\mathbf1_{W\le E}.
                                                               \tag{2}
\]
These estimates concern the whole spectral window, including
every zero mode and around every originally allowed holonomy.

## Original compact diamagnetic comparison

Let \(T_\mu\) be the unitary covariant link translation.
Its temporal value includes the true antiperiodic sign.
Then
\[
 W=4I-\tfrac12\sum_\mu(T_\mu+T_\mu^\dagger).
\]
For \(s\ge0\) expand the exponential of the hopping sum
as its entire series. Each route has a product of actual
adjoint transports and seam signs of norm one. The
absolute block-entry sum is bounded by the sum over the
same scalar periodic paths. Thus for all \(x,y\)
\[
 \|(e^{-sW})_{xy}\|_{\rm op}
        \le (e^{-sW_{\rm sc}})_{xy},                        \tag{3}
\]
where \(W_{\rm sc}\) is the scalar periodic Wilson
Laplacian on the same torus. The same finite volume
images are counted in the two expansions.
In particular the periodic scalar diagonal bound is
\[
 p_s(x,x)\le C\prod_{\mu=0}^3
                 \{(1+s)^{-1/2}+N_\mu^{-1}\},
\]
by the one-dimensional Fourier series and
\(1-\cos(2\pi n/N_\mu)\ge c \operatorname{dist}(n/N_\mu,\mathbb Z)^2\).
Using \(1_{W\le E}\le e^{sE}e^{-sW}\) under the trace
and taking \(s=1/E\) for \(0<E\le1\) gives
\[
 \operatorname{rank}P
 \le C\,12\,|\Lambda|
       \prod_\mu(\sqrt E+N_\mu^{-1}).                       \tag{4}
\]
The result extends to \(E=0\) by a limit. On an \(N^4\)
thermal torus this is \(C(N^4E^2+1)\).

## Stable heat coordinates for the complete low Pfaffian block

Fix \(0<E\le1\), let \(s=1/(4E)\), and define the map
\(A_s=e^{-sW}P\) from the full low spectral subspace to
the original full field space. By the scalar inequality
\(e^{-2s w}\ge 1-2s w\) for \(w\ge0\) and (1), one has
\[
 R_s=A_s^\dagger A_s=P e^{-2sW}P\succeq \tfrac12P .
\]
Hence all the original low directions, including exact
zeros, can be recovered by the bounded left inverse
\(S_s=R_s^{-1}P e^{-sW}\), with \(\|S_s\|\le\sqrt2\).
The inverse of \(R_s\) here is taken on \(\operatorname{ran}P\).
No inverse of \(H\) occurs in this construction.

For every low matrix \(B=PBP\) the reconstruction is exact:
\[
     B=S_s(A_s B A_s^\dagger)S_s^\dagger .
\]
In particular one can use the full signed low matrix
\(B=P L q_n(H)P\) of [the Ward spectral filter](wilson_thermal_spectral_filter.md),
where \(L\) is the Pfaffian-minor polynomial, including on singular
fields. The incidence of a single physical site as a row of \(A_s\)
is bounded by
\[
 \| (A_s)_{x,\cdot}\|^2
 \le \|(e^{-2sW})_{xx}\|
 \le C\prod_\mu(\sqrt E+N_\mu^{-1}).
\]
The first statement is the \(\ell^2\) block row norm.
The heat paths and their thermal signs are exactly the
ones in (3), with finite propagation terms before summation.
Thus this is a deterministic full-rank smoothing at the
length \(E^{-1/2}\), without losing a
low direction or saturation coefficient. It does not
replace any signed average of these low matrices.

For nonsingular endpoints the relative Kramers inertia
that can change between masses \(+t\) and \(-t\) is at most
\(C(N^4t^2+1)\) on the cubic torus. Indeed the Hermitian
matrices differ by \(2t\gamma_5\), so ordering their
eigenvalues by Weyl comparison confines all changes of
inertia to \(|H(+t)|\le2t\); apply (4) at \(E=t\).
The original real Majorana Pfaffian changes orientation
by the parity of the difference of the counts of negative
Kramers pairs. This is therefore a deterministic bound on
the dimension relevant to such a relative sign. It gives
no rare probability for its odd parity in the interacting
ensemble.

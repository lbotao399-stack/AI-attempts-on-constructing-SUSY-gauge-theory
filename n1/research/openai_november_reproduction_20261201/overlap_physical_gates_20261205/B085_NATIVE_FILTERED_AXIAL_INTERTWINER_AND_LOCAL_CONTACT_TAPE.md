# Exact chiral light-source transport with the original overlap source restored by local contacts

This concerns B08.5 on the actual massless adjoint overlap measure. It uses the original admitted donor gap, AP seam, charge orientation, full fine Grassmann integration and [all-field axial-index theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/nonabelian_center_index.md). It does not assume that the new filtered observable is the original physical coarse field; the exact local contact comparison below records their difference.

## A symmetry with an ordinary chiral action on a local light source

Write \(D=\mathrm{overlap}\), \(R=D^\dagger D\), \(\Gamma=\mathrm{chir}\), and \(J=\Gamma(1-D)\), so \(J^2=1-R\); \(R\) commutes with \(D,\Gamma,J\) and has charge transpose \(C^{-1}R^TC=R\). Fix smooth \(f\) on \([0,1]\) with \(f(r)=(1-r)^{-1/2}\) on \(0\le r\le r_0<1\) and bounded smooth continuation to one. Take smooth \(\chi=1\) near zero, supported strictly below \(r_0\). Define
\[
 J_f=J f(R),\qquad U=(1-D)f(R),\qquad
 B=\tfrac12\chi(R)(I+U).
\]
Then \(J_f^TCD+CDJ_f=0\), since \(f(R)\) commutes with the relevant factors and has charge transpose itself. The trace of \(J_f\) is exactly the original index: \(f(0)=1\), the \(D=1\) eigenspace is killed by \(1-D\), and the diagonal of \(\Gamma\) vanishes between distinct conjugate nonreal eigenspaces. Thus at \(\alpha=\pi/2\) the Berezin Jacobian in the actual admitted adjoint \(\operatorname{index}\in4\mathbb Z\) is one, and the action is unchanged. Here it is not claimed that the whole finite-mode transformation has order four.

On the support of \(\chi(R)\), \(U^\dagger U=I\) and \(\Gamma U\Gamma=U^\dagger\). Directly,
\[
 B J_f=\tfrac12\chi(R)\Gamma(U+U^\dagger U)=\Gamma B.
\]
Therefore \(Q B\lambda\) for any original covariant spin-compatible row transport \(Q\) has ordinary linear transformation \(e^{i\pi\Gamma_c/2}\) inside the exact, full interacting source functional. The rank of \(B\) can be smaller than the fine space, but no fine degree is removed from the path integral. All higher connected filtered interactions share this symmetry. For a formal Legendre output in these filtered coordinates, **if the quadratic connected matrix admits the needed inverse**, the symmetry excludes a scalar mass bilinear because \(\Gamma_c^TC_c=C_c\Gamma_c\) and \(e^{i\pi\Gamma_c/2}=i\Gamma_c\). This is an exact protected filtered statement, not yet the identification with the canonical local output.

## Original source equals protected source plus an exact local contact tape

On the invertible locus let \(G=(CD)^{-1}\). The charge transpose identity for \(B\) gives \(BGB^T=B^2 D^{-1}C^{-1}\). The difference is the original unfiltered external covariance minus the protected-source covariance:
\[
 \mathcal C=G-BGB^T=\big[(1-B^2)D^{-1}\big]C^{-1}.
\]
In spectral coordinates \(d\) on the normalized overlap circle, \(B=1-d/2+O(d\bar d)\) near zero, with the remainder smooth and divisible by \(d\) (here \(B=(1+(1-d) f(d\bar d))/2\) near zero). Thus \((1-B^2)/d\) has a smooth finite extension at zero. As a smooth function of the native unitary \(V=2D-I\), \(\mathcal C\) is rapidly local pointwise with constants independent of lattice volume and gauge field in the common admitted gap. To see this, Fourier-expand the smooth circle function; the coefficient tail beyond \(|k|\le L\) is \(O_M(L^{-M})\). Native exponential locality of \(V,V^\dagger\) gives a weighted norm \(\|V^k\|_\mu\le C_\mu^{|k|}\) by the weighted Schur product estimate. For a separation \(d(x,y)\), choose \(L\) a small fixed multiple of that separation. The truncated contribution is exponentially small in distance and the tail is arbitrarily algebraically small by unitarity. The same proof applies to \(B\). This uses a smooth filter, not an impossible exactly flattened analytic cutoff. It gives rapid locality in the fine coordinate distance before attaching the actual \(Q\) rows.

For any fixed gauge field all original ordered sources are recovered by the finite generating polynomial factorization that multiplies the filtered-source polynomial by \(\exp(\eta^T\mathcal C\eta/2)\), using the literal source order and charge sign of the canonical positive exponent (and \(Q\mathcal C Q^T\) for coarse source rows). At singular \(D\), split the exact kernel and complement. Since \(B=1\) on the kernel, the kernel-saturation factor is identical for the filtered and original sources. Any additional term of \(\mathcal C\) entirely in the kernel has zero product with that full saturation; both the contact and the charge have no mixed kernel–complement block. The exact identity therefore extends through every genuine zero sector without division by a Pfaffian or an omitted source term. The contact function is gauge dependent: the finite expansion over chosen contact pairs must be kept **inside** the original Haar/Pfaffian integration, not replaced by its mean or omitted from connected outputs.

## What remains for scoring

This separates the genuine local symmetry problem from a precise contact/normalization problem: the complete filtered source functional is chirally invariant, while the original source differs by a uniformly rapidly local gauge-dependent contact, through all source orders and topology. It remains to show that the actual interacting coarse or 1PI output uses the same soft coefficient after retaining these contacts, with uniform fixed-physical-resolution source and composite insertion bounds. Locality of each fine contact is not the needed original-weight relative estimate on its gauge average with arbitrary unfiltered source products. The inverse or Legendre step is not certified by an algebraic interpolation of the cutoff. No gate or score change is claimed.

Exact rational replay: 4,716 checks across 29 regular and seven singular normalized overlap models, with all even ordered coordinate subsets up to eight slots, including all source-zero-mode saturations. This is finite algebra, not an interacting local effective-action or continuum calculation.

# The original spinor variation of a square harmonic

Independent calculation by OpenAI Codex. Take distinct spatial directions $i,j$ on a torus of side at least three. The positively oriented elementary square has steps $(+i,+j,-i,-j)$. Let $f_l=\cos(l\theta)$, where $e^{\pm i\theta}$ are the eigenvalues of its holonomy and $l\ge1$ is an integer. Use one commuting spinor profile $\xi$ with the same value on the four corners of the square, away from the thermal seam.

At corner $c$ write its based product as $W_c=\cos\theta\,\mathbf1-i\sin\theta\,\mathbf n_c\cdot\boldsymbol\sigma$ in the original Pauli frame. Cyclic transport conjugates one based product into the next. In particular the axes at both endpoints of one oriented edge agree after parallel transport. For the original generator $T_k=-i\sigma_k/2$, differentiation of $\operatorname{tr}W_c^l/2$ along $W_c\mapsto e^{tT_k}W_c$ gives $-l\sin(l\theta)n_c^k/2$. For reverse traversal, differentiating the inverse changes this sign. Its transported endpoint produces the *same* traversal sign. Explicitly, variation of a stored positive link at its two ends gives insertions $T_k U$ and $U T_k$, respectively, after removing the $g/2$ and spin coefficient in (15). For an inverse these become $-U^{-1}T_k$ and $-T_kU^{-1}$. This proves, with the corner order starting at the base and following the square,

$$
\frac{Q_\xi f_l}{gl}=
-\frac{\sin(l\theta)}4
\sum_{\substack{c\ \mathrm{corners}\\k\ \mathrm{color\ axes}}}
 n_c^k\lambda_c^{kT} C\,\Gamma_c\xi,
\qquad
(\Gamma_c)=(\gamma_i-\gamma_j,\ \gamma_i+\gamma_j,\ -\gamma_i+\gamma_j,\ -\gamma_i-\gamma_j).
$$

At $W_c=\pm\mathbf1$ use the imaginary part of $W_c^l$ for $\sin(l\theta)\mathbf n_c$; the coefficient is then zero. Since $C$ is unitary and the Euclidean $\gamma_i,\gamma_j$ are Hermitian and anticommute, $\Gamma_c^\dagger\Gamma_c=2\mathbf1$. All four sites are distinct. Thus the squared Euclidean norm of the complete coefficient row $h$ of this canonical gluino is exactly

$$
\|h\|_2^2=\frac{\|\xi\|_2^2}{2}\sin^2(l\theta).
$$

The original Majorana insertion uses transpose as in (15). The positive-Hilbert-space norm of its complex coefficient uses Hermitian conjugation. The last equality therefore holds also for complex numerical commuting polarizations. For formal ghosts it is applied after choosing their numerical polarizations. [Original field variation (15)](../stage30_20261124/wilson/ward/current_and_ward.md)

For each spatial link field let $X$ be the normalized canonical insertion of $Q_\xi f_l/(gl)$. Split the Majorana row into its two coherent halves. The annihilation part takes the upper block rows of $S^{-1/2}$, and the creation part the lower block rows of $S^{1/2}$, up to the unitary spin change in the creation field. Here $S$ is the positive one-particle matrix of the original Fock Gaussian conjugation. Their mutual Hermitian Gram matrix is zero since $S^{-1/2}S^{1/2}=1$. The two diagonal Gram blocks are the restrictions of $S^{-1}$ and $S$; they give the original inverse spatial Wilson matrix $B_m^{-1}$ and its transpose in the paired basis. The canonical normalization is $2\kappa B_{\rm hopping}^{-1}=B_m^{-1}$, with $1+m\le B_m\le7+m$. The finite-site CAR give the following pointwise bounds on the multiplication-operator anticommutator:

$$
\frac{\|\xi\|_2^2\sin^2(l\theta)}{2(7+m)}\,\mathbf1
\ \le XX^\dagger+X^\dagger X\le\
\frac{\|\xi\|_2^2\sin^2(l\theta)}{2(1+m)}\,\mathbf1 .
$$

They survive restriction to the physical Hilbert space by gauge invariance. This uses the sum of the Hilbert norms for $X$ and its adjoint, with no reality condition identifying the two states. A coincident raw Grassmann square uses the joint coherent insertion rule. [Canonical source Gram calculation (8)](../wilson_signed_magnetic_contact/README.md)

For any normalized spatially centered ground vector $\Omega$, put $r_{2l}=\exp[-(1-\epsilon)2l\log(2l/\beta)]$ on the domain $2l\ge A_\epsilon\beta$ of the original square estimate (45), with $0<\epsilon<1$. Then $|\langle f_{2l}\rangle_\Omega|\le r_{2l}$, and $\sin^2(l\theta)=(1-f_{2l})/2$ gives

$$
\frac{(1-r_{2l})\|\xi\|_2^2}{4(7+m)}
\le \|X\Omega\|^2+\|X^\dagger\Omega\|^2
\le \frac{(1+r_{2l})\|\xi\|_2^2}{4(1+m)} .
$$

The same inequalities apply in the normalized ground projector and its fixed-spacing spatial vacuum subsequences. They certify the strength of the original ghost-dependent variation on this family of sources. [Square eigenvalue bound (45)](infinite_volume_time.md)

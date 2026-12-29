# The light hypermultiplet and its spin contact

At a regular vacuum point of [Hyper mass](hyper_mass.md) one must project the **spin** table as well as the scalar fields. In general the surviving hyper columns do not have a real basis in the input color coordinates. Here we identify the exact light multiplet table and the joint distribution of the two original spinors. This will specify the projected [BV identity](hyper_moduli.md).

## 1. A simultaneous quaternionic frame

Use a regular chart on a branch of [Counting](hyper_branches.md) with common stabilizer $H$, $\mathfrak h=\operatorname{Lie}H$, $h=\dim H$ and generic pair of vector scalars $x,y\in\mathfrak h$, as justified there away from a surface null set. Take
$$
      \mathfrak k=Z_{\mathfrak g}(\mathfrak h),\qquad
      E_0=\mathcal H^{H^0},\qquad
      P=(\mathfrak k\ominus\mathfrak h)\Phi,\qquad
      R=E_0\ominus(P\oplus IP\oplus KP\oplus IKP) .                \tag{1}
$$
Here $\Phi$ is the hyper entry at the representative $q$, $I=i$ and $K u=J\bar u$ are [Hyper classical (4)](hyper_classical.md). All complements in (1) are real metric complements. Then
$$
              N_q=\mathfrak h^2\oplus R,\qquad
          \mathcal N_q=\mathfrak h_{\mathbb C}\oplus R               \tag{2}
$$
in real horizontal and complex chiral notation, respectively. In the latter $R$ carries the complex structure $I$. In particular $R$ is quaternionic of real dimension $4r=m-2h$ and is fixed pointwise by $H$.

For a direct proof, each vector in (2) lies in the kernel of the linearized equations. The vector components commute with the original pair and kill $\Phi$; the hyper component is killed by the pair and the moment derivative. They are orthogonal to the orbit. For the hyper entries from $\mathfrak k^\perp$ this uses the vanishing of the $H^0$-average of that algebra complement and $H^0$-invariance of $\Phi$. Equality follows by the dimension count (2) of Counting. Triviality of the stabilizer action is the definition of regularity.

Choose orthonormal algebra coordinates on $\mathfrak h$ and a unitary embedding $U:\mathbb C^{2r}\to W_{\mathbb C}$ onto $R$ with
$$
            J\bar U=U J_0,\qquad
         J_0=\begin{pmatrix}0&-I_r\\ I_r&0\end{pmatrix}.           \tag{3}
$$
Existence and local smoothness follow by choosing successive unit vectors, their $K$ partners and orthogonal complements. The fixed real block containing $R$ can be taken to be $W^H$, whose complexification is the full $H$-fixed hyper space. It is invariant under $J$. Use a complex isometry $P$ from $\mathbb C^{a}$, $a=h+m/2=2h+2r$, to the full spin color space, with the two real $\mathfrak h$ embeddings on the gluino and adjoint chiral and $U$ on the hyper colors. This $P$ is a kernel frame of $Y(q)$ by Hyper bound (3)–(4). In Dirac notation write
$$
             \mathcal U=P_+\otimes P+P_-\otimes\bar P,\qquad
                           V_N=\mathcal U^\dagger .                \tag{4}
$$
Here $P_\pm$ are spin projectors. All projections of velocities are complex-linear after the real coordinate change. In particular the hyper conjugate scalar row projects by $U^T$, the ordinary scalar by $U^\dagger$.

## 2. Projection of the supersymmetry components

The light multiplet is given by (5)–(11) of Hyper classical with algebra $\mathfrak h$ abelian, hyper colors the $2r$-dimensional real module with complex structure $J_0$ and **zero** gauge generators. The residual group $H$ has its actual link law, and may be disconnected. Gauge spinors remain adjoint spinors on $\mathfrak h$. The projected scalar and spin velocities on linear derivative entries are the light table. The projected spin contact at every site is exactly
$$
                 V_N M_{\rm res}(z) V_N^T
                            = M_{\rm light}(z).                    \tag{5}
$$
In particular this identity uses transpose on the second projection. It does not require $P^T P=1$.

Here are details useful when projecting a field with **extra heavy components**.

* For $z^0$ alone, the scalar-to-spin and spin-to-scalar maps are the chiral derivative and contraction in [Matter (2)](matter_bv.md), in canonical units. Hence they commute with the indicated projections, including as maps on the whole input. Conjugate rows give the other chirality. The vector rows just use the real projection to $\mathfrak h$.
* The second supersymmetry is obtained by the right-angle rotation in [Hyper lattice (2)](hyper_lattice.md) with $\alpha=0$, $a=0$, $b=1$ in that formula. It rotates the vector spinors, acts by $-J\bar\Phi$ on hyper scalars, and fixes hyper spinors. The corresponding maps on the light components intertwine those projections by $U^\dagger J=J_0 U^T$ and its conjugate, hence also for both ghosts. In particular an orbital derivative $L_q X$ is annihilated by the projected scalar derivative on either spin shift. The real projection of $T_I\Psi$ onto $N_q$ uses only $V_N\Psi$.
* In the vector block of (5) the color changes are real. In the hyper spin subspace of the auxiliary description (5) of Hyper classical the $zz^T$ part of $M$ is zero. The spacetime $\widetilde\sigma$ are opposite-chirality blocks with identity on the two hyper slots. The two internal gauge directions have same-chirality blocks with the alternating tensor on those slots, as seen by (1) of Clifford. Under (9) of Hyper classical these give respectively the identity and $\pm J$ on hyper colors. Thus the opposite-chiral projections use $U^\dagger U=I$ or $U^T\bar U=I$. The same-chirality ones use $U^\dagger J\bar U=J_0$ or its conjugate. This proves (5) with all mixed spin terms. It also proves that the full scalar contractions at that site kill the transformed quadratic spin terms.
* At a site of (5) of Hyper mass the polynomial terms in the spin shift after projection tend to zero at order $O(s^{-1})$, with fixed polynomial losses on the offsets and normal variables. For $z^0$ alone the possible terms are the real moment in the gluino and the conjugate superpotential gradient in the chiral spinors. The site vector has the form $s f_q(u_x/s)+b_x/s$ in its frame. The first term is an exact zero of (1) of Hyper bound. The linear correction is the corresponding differential at $f_q(u_x/s)$ on $b_x$, plus $O(s^{-2}|b_x|^2)$. At $q$ the differential of the moment vanishes in $\mathfrak h$ since $L_q\mathfrak h=0$. The gradient differential vanishes upon projection because $A(q)$ is symmetric and $\mathcal N_q\subset\ker A(q)$. The change of differential costs $O(s^{-1}|u_x||b_x|)$. The second spin shift follows by the same right-angle rotation: it sends a zero to a zero, preserves the two real vector entries and the hyper space $R$ as a subspace, and commutes with the corresponding contractions above. This proof only uses a projected zero equation. Individual formal matter brackets in the ten-slot notation can be nonzero even at a flat hyper point.

## 3. The unscaled projected spinors

At the root and other sites take the same frame (4) based on $q$. In the site gauge frames retain
$$
             p=V_N\eta,\qquad \xi=V_N\chi,\qquad \ell=p+\xi .
$$
Use the **original** principal and algebraic coordinates. Define
$$
  K_D=D_0(1-D_0)^{-1},\qquad
      B_N=V_N V_N^T,\qquad J_N=I-B_N\bar B_N ,
$$
where $D_0$ is the trivial AP overlap. Conditional on the regular $q$ the normalized limiting spin Gaussian, in the inverse skew convention of [Two spinors (2)](principal_spinors.md), is
$$
 R_{(p,\xi)}=
         \begin{pmatrix}
             K_D^{-1}+B_N-J_NK_D& J_NK_D\\
                    J_NK_D&-B_N-J_NK_D
         \end{pmatrix} C^{-1}.                                     \tag{6}
$$
All unprojected heavy factors in [Hyper mass (2)](hyper_mass.md) stay in the coefficient. In particular the conditional reading in (6) means multiplication by the normalized Gaussian even when the remaining compact density at a link configuration is zero.

Indeed project inside the real fixed block before integrating the principal rows. At the limiting vertex saturation set $L=\mathcal U\ell$ in the surviving terms. The change $\chi\mapsto\chi+K_D L$ makes that coordinate and $L$ independent with forms $C(D_0-1)$ and $C K_D$. The calculation of Two spinors (2) gives (6), since $K_D$ interchanges chiralities and the positive and negative color changes are conjugates. This also reproduces the orientation in (11) of Hyper mass. There is no $B_N$ in the covariance of the sum $\ell$. For the two vector entries $B_N=1$ and $J_N=0$. For the hyper entries the $J_N K_D$ terms should in general be retained. Equations (3) and (5) do not remove these terms. They arise from the measured choice of *two* unsummed rows and go away on the ordinary smooth continuum tests by [Two spinors section 3](principal_spinors.md).

These constructions are local on the quotient. The unitary projection matrices, as opposed to a choice of a diagonalizing basis of $B_N$, vary smoothly there. Changes of quaternionic frame preserve $J_0$ in the sense (3). Changes of the local gauge representative act by the normalizer and the corresponding frame change on the light fields. Thus (5)–(6) define the intrinsic coefficient rule for transported sources. Neither formula requires a single smooth trivialization through all singular strata. See the [tangent checks](check_hyper_tangent.py).

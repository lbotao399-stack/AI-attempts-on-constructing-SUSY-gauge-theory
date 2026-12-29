# Local charges and the singlet Hilbert space of the weak limit

Use the [joint limit](singlets.md) with compact $G$ and the actual real color module $W$. The free gauge multiplet has exactly the signs and normalizations of [Maxwell (1)–(6)](maxwell.md), now with $\dim G$ colors transforming by the adjoint. We derive the remaining matter formulas and the restriction to singlets. In this note a physical color singlet is allowed to come from a joint invariant contraction of elementary fields at different points, as in the transported source domain of that limit.

## 1. Matter Ward equation

Let $\zeta$ be a commuting four-spinor, $v_\mu=\zeta^TC\gamma_\mu\zeta$, $P_\sigma=(1+\sigma\Gamma)/2$, $\xi_\sigma=P_\sigma\xi$ and $b_\sigma=-i\sigma\sqrt2$. In physical units [the matter table (2)](matter_bv.md) gives
$$
 \begin{aligned}
  Q_\zeta u_\sigma &= b_\sigma \zeta^T C \xi_\sigma,\qquad
  Q_\zeta \xi_\sigma^i =
       b_\sigma P_\sigma\gamma_\mu\zeta\,\partial_\mu u_\sigma^i,\\
  j_\nu^{\rm mat}(\zeta)&=
      \sum_{\sigma,i} b_\sigma\partial_\mu u_\sigma^i\,
                       \zeta^T C\gamma_\mu\gamma_\nu \xi_{-\sigma}^i .
 \end{aligned}                                                              \tag{1}
$$
In the first equation the matter index is the same on both sides. Indeed $\psi=\sqrt2\,\xi$ and $z=\zeta/\sqrt2$ in continuum units, with $d_\sigma/2=b_\sigma$. The matter exponent has kinetic coefficients $-\partial u_-\cdot\partial u_++\frac12 \xi^TC\slashed\partial\xi$. To vary it locally use $\rho$ times each right side of (1) for a real compactly supported smooth profile. No derivative acts on $\rho$ in the spinor variation. The scalar contribution, after reversing $\sigma$, is
$$
       \sum_\sigma b_\sigma
            \partial_\mu(\rho\zeta^TC \xi_{-\sigma})
                           \partial_\mu u_\sigma .
$$
The spinor contribution, since $\gamma_\mu^T C=-C\gamma_\mu$, is
$$
   -\sum_\sigma b_\sigma\rho\,\partial_\mu u_\sigma\,
                 \zeta^T C\gamma_\mu\gamma_\nu\partial_\nu\xi_{-\sigma} .
$$
The symmetric part of the gamma product cancels the derivative of $\xi$ from the first line. Integrating the antisymmetric part by parts kills $\partial_\nu\partial_\mu u_\sigma$ and gives the remaining profile derivative. The total is $\int\partial_\nu\rho\,j_\nu^{\rm mat}$. Thus on any elementary smeared word $A$ with both multiplets, using the gauge prescription in [Maxwell section 1](maxwell.md#1-local-transformations-and-the-current),
$$
  \langle\delta_\rho A\rangle
   =-\left\langle\int\partial_\nu\rho\,
          (j_\nu^{\rm gauge}+j_\nu^{\rm mat})\, A\right\rangle .              \tag{2}
$$

Here is a finite justification of the massless scalar argument. Work temporarily at fixed physical period with a positive scalar mass $\epsilon$, free spin shifts with the original four cuts, and a smooth profile supported away from the seams. Project fields and their variations to symmetric finite Fourier spaces. The kinetic derivatives are already in those spaces. On complex scalars use their two real variables and extend their derivatives complex linearly. The variations are off diagonal, hence divergence free. Integrating the finite Gaussian and exterior products gives exactly (2) with the additional variation
$-\epsilon^2\int\rho\sum_\sigma b_\sigma u_{-\sigma}\zeta^TC\xi_\sigma$
in the exponent. Each bilinear current or extra term has zero internal pairing between the species. Its entries pair to external tests, for which the Fourier tails converge rapidly. Remove the truncation, then the period, keeping $\epsilon>0$. Finally take $\epsilon\downarrow0$ on four-space, dominated by $|p|^{-2}$ on the scalar lines. The extra term goes to zero. There is no unsuppressed scalar zero mode in this order. This proof is an evaluation of the limit fields of [singlets (2)](singlets.md), independent of any exchange of microscopic Ward derivatives with the limit.

Move the transition region of $\rho$ to a shell of radius $R$ outside a bounded word. Each matter current line to the word is $O(R^{-3})$ since the scalar is differentiated. With $\|\partial\rho\|_\infty=O(1/R)$ the right side of (2) tends to zero, at least as $O(R^{-3})$ for the matter term. Thus the global odd derivation preserves the covariances. It acts on Wick words by the graded sum on slots. As for [Maxwell](maxwell.md), split a separated Wick label on a constant plateau, subtract the internal pairs, then take the coincidence limit inside the plateau. This gives the enclosing local action and the limiting total current. The current is a singlet because all matter indices use the invariant bilinear pairing.

The on-shell square retains an off-shell contact. Put $\zeta_\pm=P_\pm\zeta$ and $B=\zeta_+\zeta_-^T+\zeta_-\zeta_+^T$. Then
$$
 Q_\zeta^2 u_\sigma=-v_\mu\partial_\mu u_\sigma,\qquad
 Q_\zeta^2\xi=-v_\mu\partial_\mu\xi+2 B C\slashed\partial\xi .                \tag{3}
$$
The first equality uses $b_\sigma^2=-2$ and $\zeta^T C P_\sigma\gamma_\mu\zeta=v_\mu/2$. The second is [matter (4)](matter_bv.md) after the two normalizations or the direct $P_\sigma$ identity there. In a Euclidean pair the last term against $\xi^T$ is **$-2B\,\delta$** by (2) of [singlets](singlets.md). Thus even in this free limit a claim of exact translation on the coincident raw two-spinor coefficient would lose a contact. The gauge contact in the corresponding normalization is $+(\Gamma\zeta)(\Gamma\zeta)^T\delta$.

## 2. Positive reconstruction, singlets and domains

Use reflection and order reversal as in [Maxwell section 2](maxwell.md#2-reflection-and-the-positive-space) on $\chi,\xi,F$, and $\Theta u_\sigma(x)=u_{-\sigma}(\vartheta x)$ on the scalar. In addition to (4) and (5) there and a copy of the spin projector for $\xi$, the one-particle scalar norm is
$$
       \sum_{\sigma=\pm}\int \frac{d^3p}{(2\pi)^3 2|\mathbf p|}
                                  \|\tilde f_\sigma(\mathbf p)\|^2 ,
$$
with the same Laplace-Fourier transform in positive time. This follows because reflection reverses the scalar charge and the only nonzero pairing is opposite-charge. Each scalar copy has dense one-particle range by using a positive time bump as for the spinor. The Wick expansion for the reflected pairing gives the ordinary symmetric and exterior Fock product. This proves positivity and the massless energy cone. The massless scalar commutator has light-cone support by the same radial Fourier integral as for the gauge multiplet. Together with the differentiated kernels this gives graded locality of the elementary fields and the invariant Wick polynomials on spacelike separation. The Fock vacuum is the only zero-energy ray.

The action of $G$ on these one-particle spaces is real orthogonal on the color column, complexified, and commutes with their polarization projections. Take its second quantization $\mathcal U$. On the full Fock space the normalized group average
$$
                           P_G=\int_G\mathcal U(h)\,dh
$$
is the orthogonal projection onto the singlets by Haar invariance. The physical space from the transported invariant words is exactly $P_G\mathcal H_{\rm Fock}$. One inclusion follows from invariance. For the other, project a dense set of positive-time Wick tensors. On each finite list this is a constant invariant color tensor applied to that list. All test supports can be included in a bounded positive-time box with the paths inside it. The corresponding lattice words have those very limits by [singlets](singlets.md). Internal whole-word Wick subtractions can also be made by finite linear combinations of the limiting smeared words and the vacuum. This proves density after projection. On disjoint supports the ordinary pointlike invariant polynomials form the local subalgebra. We need no claim that this smaller subalgebra alone cyclically generates every projected state.

Write $Q_\zeta=\zeta^\alpha q_\alpha$. With $S=C\gamma_4$ the matter rows obey
$$
 q_\alpha\Theta A=(-1)^{|A|+1}
                \Theta\left(\sum_\beta S_{\alpha\beta}q_\beta A\right)
$$
by $S\overline C S=-C$, $S\bar P_\sigma S=P_{-\sigma}$, $S\bar\gamma_\mu S=\epsilon_\mu\gamma_\mu$ and $\bar b_\sigma=b_{-\sigma}$. The gauge rows have the same relation. Global invariance implies $q_\alpha^*=\sum S_{\alpha\beta}q_\beta$ on these forms. The argument also descends to null classes. In a one-particle inner product the contact in (3) vanishes by the opposite time supports. On Wick vectors one acts separately on the slots, with the cross terms canceling by the odd signs. Thus the four charges satisfy [Maxwell (6)](maxwell.md) on this enlarged space with exactly the same translation normalization. They commute with $\mathcal U(h)$, hence reduce to the physical subspace.

More explicitly the matrices of (1) act fiberwise at the same on-shell momentum on the scalar and spinor polarization spaces. Each row and its adjoint are bounded on bounded total energies by $2\sqrt E$, by the anticommutator and $|\mathbf P|\le E$. Truncating energy and particle number gives a common dense core on the projected space too, since both cuts commute with $P_G$. Taking maximal multiplication domains gives closed adjoint rows and self-adjoint real combinations, preserving the common smooth space $\bigcap_j D(H^j)$, as in [Maxwell section 3](maxwell.md#3-four-charges-on-a-common-dense-domain). The invariant vacuum is annihilated by all four. The [rigid-ghost complex (5)–(7)](physical.md) therefore has the displayed reduced cohomology with a single even vacuum. Positivity here is a statement about the limit correlations on the specified domain. The proof neither requires a positive coupled SQCD measure at nonzero $g_N$ nor supplies that positivity at arbitrary fixed bare coupling.

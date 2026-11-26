# The October Wilson transfer inside the canonical Majorana transfer

Use the $SU(2)$ Wilson law at the sides and normalized fundamental-trace couplings of the funded October family. Its product-Haar partition is $Z_{\rm g}$. The coefficient $\beta$ of $1-\operatorname{tr}_{\bf2}(U_p)/2$ equals twice the external unnormalized-trace coupling. Let $V_s$ be the spatial site count, $N_t$ the temporal period and $Z_m$ the original oriented thermal partition with one adjoint Wilson–Majorana field of bare mass $m$. At each finite cutoff the following comparison also holds for arbitrary positive Wilson stiffnesses independent of time, the physical antiperiodic temporal spin seam, and arbitrary real periodic or antiperiodic spatial spin seams. [October finite gauge law](OctoberSU2.lean) · [Canonical normalization](../../stage35_followup_20261124/sources/wilson_source_compatibility.md)

Write $K$ for the positive Wilson kinetic convolution, $v$ for the spatial Wilson multiplication, and $T_{\rm g}=K^{1/2}vK^{1/2}$ on the physical pure-gauge Hilbert space. Use the identical scalar Wilson normalization for both transfers, including the constant part of each plaquette price. On its gauge-invariant spatial-link and Fock Hilbert space the Majorana transfer in the same representation is $T_m=K^{1/2}vF_mK^{1/2}$. The gauge projection commutes with all these operators. For the isometry $J$ which tensors every physical gauge wavefunction with the completely occupied Fock vector,

$$
J^*T_m J=T_{\rm g}.
\tag{1}
$$

This is an identity of operators on the entire pure physical space. The previously known [constant fully occupied trial](../wilson/signed_window/critical_mass_even_period_all_real_vacuum.md) used one matrix element. The [earlier comparison to identity Fock density](../wilson/signed_window/physical_running_pressure.md) incurred an exponential volume factor.

Indeed there are $6V_s$ canonical modes, two spin copies of the three adjoint colors at each site. The top vector is a gauge singlet since each color rotation has determinant one. The hopping transfer trace is $(2\kappa)^{6V_sN_t} Z_m$, with $2\kappa=1/(4+m)$, and the one-slice hopping Fock density is $(2\kappa)^{6V_s}F_m$. The factors cancel exactly over $N_t$ slices. The one-link kinetic kernel includes the scalar $e^{-\beta}$ in $e^{-\beta}e^{\beta\operatorname{tr}_{\bf2}(U)/2}$ for either transfer. The original canonical coherent calculation gives $F_m=L^*D_m L$, with $L$ the exponential of a pair-creation operator and $D_m=\det B_m\,\Gamma(B_m^{-1})$. Here $\Gamma$ acts by the corresponding exterior power on each occupation subspace, and

$$
B_m=(4+m)I-\tfrac12\sum_{\substack{i=1,2,3\\\mathrm{spatial\ directions}}}(T_i+T_i^*) ,
\qquad (1+m)I\le B_m\le(7+m)I
$$

for the unitary adjoint spatial shifts $T_i$ with their chosen seams. The top vector is fixed by $L$, and $D_m$ on top occupation equals one by the complementary-minor identity. The same identity extends through singular $B_m$ as a polynomial. Since $K$ acts trivially on Fock coordinates, (1) holds for every real mass. For any bounded gauge-invariant spatial multiplier $M$ on a given slice the actual source step obeys

$$
J^*K^{1/2}v M F_m K^{1/2}J=K^{1/2}v M K^{1/2}.
$$

Interposing $JJ^*$ between successive steps thus reproduces the pure Wilson thermal word for arbitrary such multipliers, with its original undivided normalization. Equation (3) below concerns the original unprojected thermal trace. [Coherent density and transfer](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)

**An exact odd compression.** Assume each spatial extent is at least three, so every site has two distinct neighbors per direction. At one chosen site remove three occupied modes in a color singlet and leave all other modes occupied. The four singlets at that site have the symmetric three-spin wavefunctions on the two canonical spin components. These states over all spatial sites give an isometry $J_3$ of the physical pure-gauge space tensored with four spin copies of the spatial site space into the physical odd space. For the scalar spatial shifts $S_i$ with the actual periodic or antiperiodic spatial spin seam, let

$$
H=(4+m)^3 I-\tfrac18\sum_{\substack{i=1,2,3\\\mathrm{spatial\ directions}}}(S_i+S_i^*).
$$

In the same transfer normalization, for every real $m$,

$$
J_3^*T_m J_3=T_{\rm g}\otimes I_4\otimes H .
$$

Indeed the local pair-creation matrix in $L$ is a sum of spatial forward-minus-backward shifts. Its on-site block vanishes. A pair cannot fill two of the three holes at one site, so $LJ_3=J_3$. Fix an orientation of the full one-particle space and represent holes by signed Hodge complements of the occupation basis. Jacobi's complementary-minor identity sends $\det B_m\,\bigwedge^{6V_s-3}B_m^{-1}$ to $\bigwedge^3 B_m^T$ on holes. Polynomial continuation covers singular $B_m$. A one-particle matrix element between sites is $w I_2\otimes R$ with $R$ an adjoint color rotation. The scalar $w$ is $4+m$ on site, minus half the seam sign on a bond, and zero otherwise. For a spin vector $u$ and an oriented orthonormal real color basis $f_1,f_2,f_3$, the three-hole singlet $\bigwedge_{j=1}^3(u\otimes f_j)$ is multiplied by $w^3\det R=w^3$ between these sites. Polarizing $u$ gives the four independent symmetric spin components. This proves the stated matrix on all the gauge wavefunctions, and the scalar shifts commute with the pure transfer. With a bounded gauge-invariant spatial multiplier inserted inside each source step, its compressed gauge factor is again $K^{1/2}vM K^{1/2}$.

At $m\ge-1$ the full transfer is positive, including the endpoint by polynomial continuity. At all real masses it is selfadjoint. Thus, at $m\ge-1$ for every temporal period and at all real $m$ for every even temporal period, the original odd thermal trace satisfies

$$
\frac{Z_m^-}{Z_{\rm g}}\ge
4\sum_{\substack{p\\\mathrm{actual\ spatial\ spin\ momenta}}}
\left[(4+m)^3-\tfrac14\big(\cos p_1+\cos p_2+\cos p_3\big)\right]^{N_t}>0 .
$$

This uses contraction of the Schatten $N_t$ norm under isometric compression. For even $N_t$ the $N_t$th power of this norm is the thermal trace of the $N_t$th power also for a selfadjoint indefinite transfer. At least one Fourier eigenvalue of $H$ is nonzero because each nearest-neighbor hopping is nonzero. The uncompressed signed odd sector consequently has strictly positive thermal weight already at finite cutoff for these masses and periods. The projected dispersion and the original odd-sector trace bound use the bare lattice time unit.

**Signed denominator and both parity sectors.** For $m>-1$ define the positive number

$$
D_{\rm per}(m)=
\prod_{\substack{p\\\mathrm{periodic\ spatial\ momenta}}}
\left(4+m-\cos p_1-\cos p_2-\cos p_3\right)^6 .
\tag{2}
$$

The momenta are those of the untwisted periodic spatial box, including when the actual spin seam is antiperiodic. For $z=(7+m)^{-N_t}$ put $S(z)=1+z^2+4z^3+z^4+z^6$. Let $Z_m^{+}$ and $Z_m^{-}$ be the traces of $T_m^{N_t}$ on the even and odd physical Fock sectors. They add to the original signed thermal vacuum $Z_m$. Then

$$
\frac{Z_m^\pm}{Z_{\rm g}}
\ge D_{\rm per}(m)^{N_t}
\frac{S(z)^{V_s}\ \pm\ S(-z)^{V_s}}{2}.
\tag{3}
$$

In particular

$$
Z_m\ge D_{\rm per}(m)^{N_t} S(z)^{V_s}Z_{\rm g},\qquad
Z_m^-\ge4V_s (7+m)^{-3N_t} D_{\rm per}(m)^{N_t}Z_{\rm g}.
\tag{4}
$$

These are finite-cutoff estimates for the unprojected physical thermal transfer starting at the original signed bare mass. A bounded nonnegative gauge-invariant spatial multiplier, identical at each time, may multiply $v$ on both sides. Positive temporal Wilson convolutions may also have different stiffnesses on different spatial bonds. For these probes use the undivided inequality obtained by multiplying (3) by the corresponding pure partition. Its ratio form applies whenever that partition is strictly positive.

**Spatial determinant.** Write $H=\tfrac12\sum_i(T_i+T_i^*)$. Its norm is at most three. Since $4+m>3$, the absolutely convergent trace-log series gives

$$
\log\det B_m=6V_s\log(4+m)-
\sum_{\substack{l\ge1\\\mathrm{hopping\ powers}}}\frac{\operatorname{Tr}(H^l)}{l(4+m)^l}.
$$

Each closed spatial nearest-neighbor walk in $\operatorname{Tr}(H^l)$ has positive scalar weight $2^{-l}$, two spin copies, and the trace of a real orthogonal three-color matrix with a possible spin-seam sign. Its signed color trace is at most three. The flat links with periodic spin seam attain three on every walk. Therefore $\det B_m(U)\ge D_{\rm per}(m)$ on every configuration, including the boundary of the spatial gauge chart.

**Occupation sectors.** For a vector of fixed particle degree $r$, its degree-$r$ component after $L$ is the original vector and all other components have higher degree. Distinct degrees are orthogonal for the positive $D_m$. On degree $r$ every eigenvalue of $D_m$ is at least $\det B_m/(7+m)^r$. For any physical pure-gauge wavefunction tensored with a fixed degree-$r$ local color-singlet vector, the quadratic form of $T_m$ consequently dominates $D_{\rm per}(m)(7+m)^{-r}$ times the pure transfer form. The inequality holds on the whole tensor product with that singlet multiplicity because the bound is pointwise in the Fock fiber. On a single spatial site the second quantized space is the exterior algebra of two spin copies of the adjoint color triplet. The exterior powers at degrees $0,1,2,3$ of one triplet are respectively $\mathbf1,\mathbf3,\mathbf3,\mathbf1$. In the tensor product of the two copies a scalar occurs once when both are singlets or both triplets. The local degree polynomial is therefore

$$
(1+z^3)^2+(z+z^2)^2=1+z^2+4z^3+z^4+z^6 .
$$

Its $V_s$th power counts the physical tensor product of independent local singlets by total particle degree. Denote the degree-$r$ multiplicity by $a_r$. In each parity space pinch $T_m$ onto its orthogonal subspaces consisting of all physical pure-gauge wavefunctions tensored with these singlets of each such degree and onto their joint orthogonal complement. Pinching contracts each Schatten $N_t$ norm, by averaging unitary block-sign conjugations and the triangle inequality. On each chosen block, positive compact min–max bounds every eigenvalue from below by the corresponding eigenvalue of $D_{\rm per}(m)(7+m)^{-r} T_{\rm g}$ repeated $a_r$ times. Taking $N_t$th powers and adding yields (3). At $N_t=1$ the same proof is trace additivity with a nonnegative complementary trace. No signed Pfaffian was divided pointwise.

For the fully occupied isometry in (1), positive-eigenvalue min–max additionally compares every pure transfer eigenvalue with an even Majorana eigenvalue at all real masses. The even-sector trace dominates $Z_{\rm g}$ for every even $N_t$, including outside $m>-1$, because the negative transfer eigenvalues also have nonnegative even powers. These comparisons concern absolute transfer eigenvalues with the common finite normalization. Relative energy gaps and the massless continuum normalization require control of the interacting leading eigenvalue.

The rational replay compares the normalized ordinary and hopping Pfaffians to the coherent determinant on nine thermal backgrounds, checks all 128 compressed three-hole matrix elements on two color fibers with both bond signs directly from nine-particle minors, evaluates 48 spatial determinant comparisons, and computes the seven local singlet multiplicities as joint kernels of the three infinitesimal color rotations. [Replay](check_majorana_transfer_compression.py) · [Pinned hopping Fock formula, (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

**Several disjoint spatial bonds.** On a periodic spatial box of sides $L_1,L_2,L_3\ge3$, choose bonds from $(3j,2k,2l)$ to $(3j+1,2k,2l)$ with $0\le j<\lfloor L_1/3\rfloor$, $0\le k<\lfloor L_2/2\rfloor$ and $0\le l<\lfloor L_3/2\rfloor$. Write $M$ for their count. Distinct bonds have no neighboring endpoints, including across the periodic seams. On each bond retain the fully occupied state or one three-hole singlet at either endpoint. All tensor products of these states are fixed by pair creation because no allowed pair of holes sits on neighboring sites. The one-step hole matrix has zero entries between different bonds. Each complementary minor therefore factors over bonds with the same occupied-hole count in bra and ket, and vanishes if these counts differ on any bond.

Within each one-triple block the spin factor is the four-dimensional identity. The two endpoint eigenvalues are $(4+m)^3+1/8$ and $(4+m)^3-1/8$, independent of the seam sign. Thus the compressed step is the pure Wilson transfer tensored with $M$ independent bond matrices, each having the even entry one and those two fourfold odd eigenvalues. Put
$$
 t=4\left(\big[(4+m)^3+1/8\big]^{N_t}+\big[(4+m)^3-1/8\big]^{N_t}\right).
$$
Taking the trace on each parity of the compressed space gives, for every real $m$ on even temporal periods and for $m\ge-1$ on every temporal period,
$$
 \frac{Z_m^\pm}{Z_{\rm g}}\ge\frac{(1+t)^M\pm(1-t)^M}{2}.
$$
For even $N_t$ the binomial expansion gives $t\ge8^{1-N_t}$. In particular the original signed thermal partition satisfies $Z_m/Z_{\rm g}\ge(1+8^{1-N_t})^M$ uniformly in the bare mass and in the positive, time-independent gauge stiffnesses. This bound concerns fixed temporal length in lattice units.

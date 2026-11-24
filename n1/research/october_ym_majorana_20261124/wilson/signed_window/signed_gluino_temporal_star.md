# Three adjacent slices with open adjoint gluino lines at arbitrary vanishing mass

Use the [equal-time hierarchy](signed_slice_gluino_hierarchy.md) on the original cubic thermal Wilson lattice at $g_N^2=K/\log N$ and any real $m_N\to0$. Fix a central fine time $t$. At $t$ allow an arbitrary fixed ordered family of original coherent gluino components. At $t-1$ allow any fixed family of the upper-side-facing coherent *creation* components, and at $t+1$ any fixed family of the lower-side-facing coherent *annihilation* components. Here the convention is the increasing-time transfer word $c_{i_1}\cdots c_{i_r}Wc^*_{j_1}\cdots c^*_{j_s}$, with $W=vF$ the positive spatial Wilson and canonical Fock multiplier. Thus the creations at $t-1$ occur immediately before the electric convolution and the annihilations at $t+1$ immediately after the next convolution.

Carry every exterior color down its **original temporal edge** onto $t$, then along fixed spatial paths on that slice to a common root. Components at $t$ use those spatial paths directly. Keep the original ordered colors, including any contractions between different time slices. The full rooted source tensor at these fixed offsets tends to the free massless infinite Wilson tensor with its same three adjacent times. In total variation on the central spatial gauge field its error after subtracting that constant tensor times the true central gauge marginal tends to zero. Thus an arbitrary bounded function of all spatial links at $t$ is an allowed spectator. These temporal lines can have nontrivial adjoint charge on both slabs, including a two-point function with one field on each of the exterior slices.

**Exact reduction.** Put the global thermal seam outside the three marked times. Temporally gauge-fix the two marked slabs to identity, keeping the original temporal projection on the remote seam. In this gauge every temporal transport in the insertion is identity. All fixed open spatial paths now depend only on the central spatial configuration. Use individual spin-color components before summing their transported coefficients, so the bare canonical operators at the two exterior times are gauge-independent operators on Fock space. Let $J$ denote their ordered product of creations on the first slice and $I$ their ordered product of annihilations on the third. Let $C,D$ be respectively the ordered annihilation and creation products of the central original monomial. With its prescribed coherent reordering sign, the marked segment of the increasing-time word is exactly

$$
            W_{t-1} J K_\beta C W_t D K_\beta I W_{t+1}
          = W_{t-1} K_\beta (J C)W_t(D I) K_\beta W_{t+1}.           \tag{1}
$$

Indeed the convolution $K_\beta$ acts only on the spatial Haar variables, and hence commutes with the bare $I,J$ on the entire gauge–Fock Hilbert space. The central spatial-path coefficients and gauge spectator multiply the central word in (1). They may be restored after proving (1) on each fixed index component. There is no Gauss projection between the factors in (1). At the remote seam the original projector remains, and undoing temporal gauge restores the two original transporting edges, with the charge-conjugate orientation on a creation row. Thus (1) retains the charged intermediate propagation exactly.

The resulting single central insertion in the positive slice transfer is

$$
       F^{-1/2}(J C)F(D I)F^{-1/2}
       =[F^{-1/2}(J C)F^{1/2}][F^{1/2}(D I)F^{-1/2}].             \tag{2}
$$

No factor was moved through a different fermion row. In particular a product in (2) need not be in coherent normal order: the original inter-slice contacts are fixed by (1), and the order $JC$ and $DI$ is kept when evaluating its canonical anticommutators. The original polynomial on each individual slice was coherently ordered before (1).

Conjugation in (2) applies the [one-slice matrix](signed_slice_gluino_hierarchy.md) $S^{-1/2}$ or $S^{1/2}$ to each corresponding canonical row. Both are uniformly bounded and approximable in row norm by finite spatial gauge-path polynomials. These approximants use the same endpoint transports for every exterior field on the central slice. In its positive marginal each closed spatial word on a fixed patch tends to identity in mean square. Applying the rooted pure canonical vacuum result and then removing the uniform row approximation therefore evaluates (2) at its flat three-slice value. Purity gives the same convergence uniformly with any central gauge spectator of modulus at most one, by domination in that one slice. In the flat theory (1) and (2) are exact transfer identities with the original two one-step gaps. This proves the claimed three-slice tensor, including charged contractions and contacts at coincident spatial positions.

For instance $C=D=1$, one exterior creation and one exterior annihilation give the central covariance of their $S^{-1/2}$ and $S^{1/2}$ conjugated rows in that order around $F$. This is the original free two-step projected propagator contracted with the central spatial Wilson path and its two temporal edges, for every fixed $m_N\to0$ in the sense of the stated limit. The complementary outer coherent polarizations and chains with multiple uncollapsed temporal steps carry separate transfer factors.

## All coherent components on a single charged temporal slab

On two adjacent slices allow every coherent component. On the lower slice use original creation rows $c^*(f)$ and replace an annihilation row by $c(B_m f)$; on the upper slice use original annihilation rows and replace a creation row by $c^*(B_m f)$. The convention is $c(f)=c^*(f)^*$ for a column $f$ and the Hermitian spatial occupation matrix $B_m$. Each $f$ is a fixed local canonical coordinate or a finite linear combination with spatial parallel transports to its chosen root. The inserted $B_m$ is the original nearest-neighbor spatial multiplier, including its original mass. It has spectrum in $[1+m,7+m]$ and $B_0(I;p=0)=I$. Contract arbitrary exterior color indices across the slab with the actual temporal transport at the root. More generally one may use finitely many temporal edges and connect their endpoints by fixed individual spatial paths on each slice. The resulting **gauge-invariant** complete ordered tensor evaluation converges to its free infinite massless value, with the same smearing, finite paths and temporal separation. This includes an uncontracted color channel within each individual slice. The following proof uses fixed finite path polynomials on both faces of the marked slab.

The canonical Fock density factors as $F=e^Q\det B_m\,\Gamma(B_m^{-1})e^{Q^*}$ with $Q=-c^T A_{\rm can}c/2$ the finite-range annihilation-pair generator. Since $Q^*$ contains only creations,

$$
 F c^*(B_m f)F^{-1}=e^Q c^*(f)e^{-Q}=c^*(f)+[Q,c^*(f)],
 \qquad F^{-1}c(B_m f)F=(c^*(f)+[Q,c^*(f)])^* .                   \tag{3}
$$

The final commutator is a local annihilation row since $A_{\rm can}$ is nearest-neighbor. Products of any fixed number of these rows and the kernel-facing bare rows are therefore bounded canonical polynomials with coefficients finite polynomials in spatial gauge links. Temporally gauge-fix the central slab and remove the projector to a distant seam as above. Moving the lower annihilation rows to the right of $W_l$ and the upper creation rows to the left of $W_u$ by (3) writes the exact insertion as $W_l A_l K_\beta A_u W_u$, summed over the finite contracted color components, with $A_l,A_u$ of this bounded finite-polynomial type. Relative ordering inside each product is inherited from the coherent source word. The individual component factors can transform in any of the fixed open color representations.

In the positive neutral electric state with transfer $L=K_\beta^{1/2}W K_\beta^{1/2}$, the marked replacement of the central $K_\beta$ has relative operator

$$
 K_\beta^{-1/2} A_l K_\beta A_u K_\beta^{-1/2}.
$$

Compare it with $K_\beta^{-1/2}A_l A_u K_\beta^{1/2}$, which places both face factors on the lower slice. First use a finite cutoff on the participating electric spins. Every individual face factor is a finite sum over fixed bounded spin shifts on its finitely many bonds, by Clebsch–Gordan decomposition. Each block-shift piece has norm at most that of its original factor, by orthogonality of its input and output sectors, also on the full gauge–Fock space. Write $\lambda(\boldsymbol j)$ for the product of the marked-bond convolution eigenvalues on their joint labels $\boldsymbol j$. In a pair of shifts with successive input, middle and output labels $\boldsymbol j,\boldsymbol j',\boldsymbol j''$, the scalar difference multiplying their ordered product is precisely

$$
 \left[\frac{\lambda(\boldsymbol j)}{\lambda(\boldsymbol j'')}\right]^{1/2}
 \left[\frac{\lambda(\boldsymbol j')}{\lambda(\boldsymbol j)}-1\right].
$$

Its square tends to zero in the positive physical input state. Indeed fixed neighboring Bessel ratios and their reciprocals are bounded by $C(1+\max_e d_e/\beta)^C$ and tend uniformly to one as $\max_e d_e/\beta\to0$, where $d_e=2j_e+1$. The [high-spin moment bound](signed_multitime_gluino_singlets.md) controls every fixed power on these finitely many bonds, including the truncation tails, and $d_e/\beta\to0$ in probability. For each fixed pair of shifts different inputs have orthogonal outputs. Its squared operator is thus bounded above by the input scalar squared times $\|A_l\|^2\|A_u\|^2$, before taking any Gauss restriction. Summing finitely many pairs and components gives zero limiting thermal mean for the difference by Cauchy–Schwarz. Restoring the neutral projector on the remote seam requires only that the **complete** contracted product be invariant. Individual shifts and charge components in the intermediate slab may act on charged sectors. The same inequalities and the finite-volume factorial tail justify untruncating the electric spins in the exact convolution identity.

The collapsed insertion $W_l A_l A_u$ corresponds in the positive slice trace to $F^{1/2}A_l A_u F^{-1/2}$. Its local rows involve the same uniformly bounded $S^{1/2}$ conjugation as (2). Spatial paths converge to their flat values in the positive rooted slice and the equal-time pure canonical theorem computes its free value. At flat links the collapse is exact for the full two-time coherent product because the pure gauge convolution commutes with all its constant canonical rows. This proves the two-slice claim with genuine fundamental gauge integration and its charged temporal connecting lines.

# Independent review of rotation of the temporal Wilson clover

OpenAI Codex. Use the ordinary signed $SU(2)$ gauge integral with one adjoint Wilson–Majorana gluino, physical temporal antiperiodicity along direction $0$, periodic spatial spin signs, $N\ge3$, $V=N^4$, $\beta=4/g^2$, $0<g\le1$, and $|m|\le1/2592$. The clover $F_{\mu\nu}$ has the generator components of [the Wilson source identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md). Thus $|F|^2=-2\operatorname{tr}F^2\le4$. Write $E_i=|F_{0i}(x)|^2$ for one of the three electric planes at a fixed site.

## Comparison with a physical spatial-slice observable

For a chosen $i$, quantize along a spatial axis $j\ne i$. Coordinates $0,i$ now belong to the same spatial slice, and $E_i$ is a positive multiplication operator of norm at most four. The fixed old-time antiperiodic sign is a *spatial* spin sign in this transfer. It only replaces some real unitary spatial shifts by their negatives; the bounds on the Fock density, the physical gauge projection and the magnetic pressure estimates persist. The compact Wilson action itself is invariant under the coordinate change; the spin Clifford lift implements the change of frame. Thus if $j$ is antiperiodic in the new trace, the ordinary thermal expectation satisfies $c g^2\le\langle E_i\rangle_A\le Cg^2$ uniformly with all the stated masses and periods. In comparing with the original theory, however, $j$ was periodic. Denote by $T$ the same positive transfer with the fixed spatial spin signs and by $\Pi$ its Fock parity. Let $p_-=\operatorname{Tr}_{\rm phys}(P_-T^N)/\operatorname{Tr}_{\rm phys}T^N$, with $P_-=(1-\Pi)/2$. The exact original expectation is

$$
 \langle E_i\rangle_P=
 \frac{\langle E_i\rangle_A-2\langle P_-E_i\rangle_A}{1-2p_-},\qquad
 1-2p_-=Z_{\mathrm{AP}_0,\mathrm P_j}/Z_{\mathrm{AP}_0,\mathrm{AP}_j}>0.
$$

Both partitions are positive by quantizing along direction $0$ with its original spin sign. As $0\le E_i\le4I$, the two conditional parity means lie in $[0,4]$. Their difference gives

$$
 |\langle E_i\rangle_P-\langle E_i\rangle_A|
 \le\frac{8p_-(1-p_-)}{1-2p_-}.
$$

For an even bounded insertion $B$ of either sign replace eight by $4\|B\|$. These estimates follow directly from the two commuting parity projections and the trace; no independence of $E_i$ and parity is used.

The common-spin estimate proved in [the signed Ward review](../wilson_compact_ward_root/ward_review.md) supplies an explicit regime with $p_-=o(g^2)$. Use $c_*=1/146279772979200$, $u=c_*g^2$, $b=m+u>0$, $\rho=1/1016064$, $N>2\lceil u^{-1/2}\rceil+2$, and $\eta=N^4e^{-\rho/u^2}<1/4$. There the sixteen occupancy events are identical. In particular,

$$
 p_-\le\eta+\frac{192N^4}{Nb}e^{-Nb/16}.
$$

On $g_N^2=K_0/\log N$, $Nb\ge80\log N$ suffices for $p_-=o(g_N^2)$, with either mass sign. For large periods on that range the temporal clover obeys $c g_N^2/2\le\langle E_i\rangle_P\le C' g_N^2$ at signed bare mass. This includes the strip of negative masses down to $-c_*g_N^2+80\log N/N$. At general mass the exact thermal comparison alone gives $p_-<1/2$. This is insufficient for the lower bound: even a diagonal positive bounded observable can be concentrated in the odd subspace, making its normalized parity trace negative. A global positive lower bound on $Z_P/Z_A$ alone would control only an upper absolute norm and would not isolate a positive temporal clover expectation.

## Exact temporal-gluino contact

For the color components of $\Gamma=\gamma(F)$ use the electric Clifford operator $\Gamma_E=\sum_{i,\,\mathrm{spatial\ axes}}\gamma_0\gamma_i F_{0i}$ and the probe $O_E=\bar\lambda\Gamma_E$, with canonical site and color contraction as in the magnetic source proof. The full Berezin Dirac equation is a polynomial identity through every Pfaffian kernel. Under simultaneous spatial inversion the averaged product of one electric and one magnetic curvature vanishes. Distinct electric bivectors anticommute and each squares to $-I_4$. Hence at every signed mass exactly,

$$
 \left\langle\Gamma(x)(D_W\lambda)(x)O_E(y)\right\rangle_m
 =-\delta_{xy}\left\langle\sum_{i,\,\mathrm{spatial\ axes}}|F_{0i}(x)|^2\right\rangle_m I_4.
$$

Thus the preceding rotation estimate controls the coefficient after dividing both currents by $g$ in its indicated window. For each individual electric plane the link variation of its probe produces bounded spatial-link coefficient two-gluino insertions in the $j$-quantized frame: every affected link and its neighboring gluino endpoints lie in directions $0,i$, and are in the same rotated spatial slice. The ordinary physical coherent operator bound therefore applies with constants uniform on the compact hopping interval. Restoring the periodic supertrace costs at most the factor $(1-2p_-)^{-1}$ on such bounded insertions. This gives a signed $O(g^2)$ bound on the link-variation term there; a lower bound for the complete supersymmetry variation does not follow from a lower bound for its Dirac contact alone.

## Nonnegative bare masses

For $m\ge0$ the canonically oriented Wilson Pfaffian is pointwise nonnegative, by positive accretivity for $m>0$ and continuity at $m=0$. The original path measure is a probability law, so the log partition for a positive or negative temporal clover tilt is convex directly by the usual variance identity. The unmodified comparison $Z_m\ge c^V Z_{\rm gauge}$ and the bound $|\mathrm{Pf}(CD_W)/\mathrm{Pf}C|\le9^{6V}$ continue to hold. All pure-gauge conditional-link disk estimates and the pure-gauge single-plane convolution comparison in [the magnetic review](../wilson_signed_magnetic_contact/pressure_review.md) work with the $0i$ plane. Consequently $c'g^2\le\langle E_i\rangle_m\le C'g^2$ for every $N\ge3$, $0<g\le1$ and $0\le m\le1/2592$ without any spin-comparison leakage condition. Convexity of this temporal path tilt has not been established for general signed $m<0$.

## Fixed-period compact coefficient at both mass signs

There is a second result at *every* mass in the stated interval, with the weak-coupling limit taken first. Apply the original logarithmic cone calculation to the coincidence clover pair on its four leaf faces. The polynomial vacuum and every fixed derivative in $m$ are uniformly bounded at fixed $N$. At each central orbit the thermal free kernel has a positive gap throughout the compact mass interval (the only possible sine-free temporal momentum has a Wilson term at least two). Thus the central oriented vacuum Pfaffian is uniformly positive in this fixed-period argument. Products of clover norms are bounded by a fixed multiple of the gauge action, so the compact-core and regular-flat errors obey the same estimates as the single-spatial-plaquette proof. In the central annular limit the nonconstant clover is the ordinary lattice curl multiplied by $\cos(k_\mu/2)\cos(k_\nu/2)$. The constant commutator has color-traced covariance equal to the identity on two-forms divided by $V$; its centered cross term against the independent ordinary curl vanishes. The vacuum Pfaffian factor cancels from the normalized coefficient. Thus for any plane and fixed $N$,

$$
 \lim_{g\downarrow0}\frac{\langle|F_{\mu\nu}(x)|^2\rangle_m}{g^2}
 =\frac1V+\frac3V\sum_{\substack{k\ne0\\\mathrm{periodic\ lattice\ momenta}}}
 \cos^2(k_\mu/2)\cos^2(k_\nu/2)
 \frac{\widehat k_\mu^2+\widehat k_\nu^2}{\widehat k^2},
 \qquad \widehat k_\mu=2\sin(k_\mu/2),\quad \widehat k^2=\sum_{\rho,\,\mathrm{axes}}\widehat k_\rho^2.
$$

The result is uniform in $m$ with any fixed finite number of mass derivatives at this period. Hypercubic symmetry makes the coefficient equal for all six planes. In the subsequent $N\to\infty$ limit the bounded integrand is Riemann integrable (its only possible discontinuity is the point $k=0$), and its Brillouin-zone integral is strictly positive on an open set. This supplies the temporal contact coefficient at all the selected signed masses in the ordered limit. It does not show uniformity on a coupled critical trajectory.

## Exact transfer identity for the actual signed temporal clover

This gives a one-sided estimate at every mass in the stated interval. Place the temporal gauge seam outside the two transitions adjacent to $x$; retain its Haar average as the physical gauge projection $P$. Write $U,V$ for consecutive slices of spatial links, $r$ for the spatial site of $x$, and $a(U,V)$ for the following three real Pauli coefficients:

$$
 a(U,V)=\operatorname{Im}(V_{r,i}U_{r,i}^{-1})
       +\operatorname{Im}(U_{r-i,i}^{-1}V_{r-i,i}),\qquad a(V,U)=-a(U,V).
$$

The two future and the two past clover leaves give the exact generator vector $-[a(U_{t-1},U_t)+a(U_t,U_{t+1})]/2$. Use the actual Wilson kinetic kernel $K(U,V)=\prod_{e,\,\mathrm{spatial\ bonds}}W_\beta(U_e^{-1}V_e)$ and the unprojected physical-factor transfer $T=MKM$, $M=(vF_{\rm can})^{1/2}$. Let $D^j$ be the sum of the derivatives on the first kernel argument $U$ for left multiplication on the outgoing bond $(r,i)$ and right multiplication on the incoming bond $(r-i,i)$ by $e^{s\mathrm i\sigma_j}$. These are the Pauli, not the half-Pauli, group derivatives. Each $D^j$ is skew adjoint on Haar space and commutes with the central convolution $K$. For either quaternion $q_1=V_{r,i}U_{r,i}^{-1}$ or $q_2=U_{r-i,i}^{-1}V_{r-i,i}$ the derivative sends $q\mapsto q e^{-s\mathrm i\sigma_j}$ or $q\mapsto e^{-s\mathrm i\sigma_j}q$, respectively. It takes the real component to its $j$ imaginary component and that component to minus the real component. Differentiation therefore gives the exact kernel identities

$$
 a^jK=\beta^{-1}D^jK,\qquad
 |a|^2K=\beta^{-2}\sum_{j,\,\mathrm{color\ axes}}(D^j)^2K
     +\frac3\beta(q_{1,0}+q_{2,0})K.
$$

Here the left sides and the last term are pointwise kernel products. On the right $D^jK$ also represents operator composition, and Fourier factorial decay makes all the differentiated kernels bounded at each finite cutoff. The operator with kernel $a^jK$ is skew adjoint. Put $B^j=M[a^jK]M$. It too is skew adjoint; it transforms covariantly at site $r$. The adjacent transitions have identical kernels in the fixed temporal gauge, and the contraction at their common slice closes the color representation. Thus the exact signed cross term between the two pairs of leaves is

$$
 -\frac{1}{Z_m}\sum_{j,\,\mathrm{color\ axes}}
 \operatorname{Tr}\left(P T^{N-2}(B^j)^\dagger B^j\right)\le0.
$$

Positivity here uses $P T^{N-2}\ge0$; no individual $B^j$ must preserve the gauge-invariant subspace. The two same-transition terms each contribute one insertion of $M[|a|^2K]M$. The two $q_{k,0}$ terms have the same signed temporal plaquette-trace expectation $\langle\operatorname{tr}U_{0i}/2\rangle_m$. The operator $-\sum_j(D^j)^2K$ is nonnegative by central convolution and commutation; conjugating by $M$ preserves its sign. Keeping all coefficients gives

$$
\begin{aligned}
 \langle E_i\rangle_m
 ={}&\frac{3}{\beta}\langle\operatorname{tr}U_{0i}/2\rangle_m
 -\frac{1}{2\beta^2 Z_m}\operatorname{Tr}\!\left(P T^{N-1}M\big[-\!\sum_{j,\,\mathrm{color\ axes}}(D^j)^2K\big]M\right)\\
 &-\frac{1}{2Z_m}\sum_{j,\,\mathrm{color\ axes}}\operatorname{Tr}\!\left(P T^{N-2}(B^j)^\dagger B^j\right).
\end{aligned}
$$

The two subtracted terms are nonnegative. By the one-bond kinetic bound in [the electric flux review](../wilson_signed_electric_flux/review.md), $|\langle1-\operatorname{tr}U_{0i}/2\rangle_m|\le C/\beta$. Therefore for all $N\ge3$, $0<g\le1$, and both signs of $m$ in the given interval,

$$
 \langle |F_{0i}(x)|^2\rangle_m\le (3/\beta)(1+C/\beta).
$$

This direct estimate for the original signed electric clover uses the actual four leaf paths. The exact identity specifies the missing control for a lower bound: after multiplying the last two terms by $2\beta^2$, their sum must be controlled on the scale $\beta$. An absolute-value estimate alone would permit a constant depending on this bound. A strictly positive order-$g^2$ lower bound requires the corresponding coefficient to lie strictly below the positive contact in the identity.

## Arbitrary polarizations at separated original times

Fix a one-clover, one-gluino field $A(x)$ in a single plane, with fixed spin matrix and any free spinor component. The spatial and temporal parts of the original supercurrent and $\chi$ are finite sums of these fields. With the temporal seams away from its strip, the insertion is a two-step integral operator on the original physical Hilbert space. In temporal gauge its kernel from spatial slices $U_-$ to $U_+$ is

$$
 W_A(U_-,U_+)=\int dU_0\, T(U_-,U_0)\,
 \widehat A(U_-,U_0,U_+)\,T(U_0,U_+).
$$

Here the centered canonical linear gluino is mapped by the exact one-slice coherent dictionary, including its hopping normalization. The clover is its original scalar color coefficient, a function of the three displayed slices (of the center alone for a magnetic clover). Summing its color indices gives a gauge-invariant kernel under simultaneous spatial site gauge rotations. Endpoint multiplication factors are those already contained in each $T(U,V)=M(U)K(U,V)M(V)$; their product on the central slice, with the coherent insertion between them, is precisely the original inserted Fock kernel. At fixed cutoff the compact integrals and all finite-dimensional Fock matrices are bounded, so no uniform operator-norm estimate for this two-step kernel is needed. Reversal and complex conjugation of the kernel yield $W_A^\dagger=W_{\Theta A}$: the transfer kernels exchange their arguments under adjoint, the linear Majorana row obeys $\Theta\lambda=-C\gamma_0\lambda$ at reversed time, and the clover plane is preserved, with the temporal-plane sign for a time reflection. Odd order is retained from the original coherent trace. [Explicit source adjoint and kernel, Sections 2 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

For two such fields $A,B$ at original time-center separation $3\le d\le N-3$, their strips are disjoint. Write $a=d-2$, $b=N-d-2$ for the numbers of unmarked transfer steps. The exact normalized original product is the ordinary physical trace $\operatorname{Tr}(W_A T^a W_B T^b)/Z_1$ in the prescribed order; changing the odd order only changes its fixed sign. $Z_1$ is the original one-antiperiodic-direction partition. Hilbert–Schmidt Cauchy–Schwarz with $X=T^{b/2} W_A T^{a/2}$ and $Y=T^{a/2}W_B T^{b/2}$ gives

$$
 |\operatorname{Tr}XY|\le
 [\operatorname{Tr}(W_A T^a W_A^\dagger T^b)]^{1/2}
 [\operatorname{Tr}(W_B^\dagger T^a W_B T^b)]^{1/2}.
$$

Each norm square on the right is an original thermal pair of one field and its time adjoint at the same spatial base, separated in original time. Choose for that pair a spatial direction $j$ absent from its particular clover plane. All gauge links and the two original gluino coordinates of the pair are on one rotated $j$ slice. The original boundary condition along $j$ is periodic, with old-time antiperiodicity retained as a spatial spin sign. The normalized expectation of the pair is therefore its rotated parity-inserted trace divided by $Z_1$. Let $Z_2$ denote the new ordinary trace when direction $j$ is antiperiodic, keeping every other spin sign. Its value is independent of which of the three spatial axes is chosen by spatial cubic symmetry.

On the rotated slice apply the coherent dictionary to the *entire ordered two-row polynomial at once*. Its multiplication matrix $\widehat O(U)$ has pointwise Fock norm at most $C|F_{\mu\nu}(x)|\,|F_{\mu\nu}(y)|$. This follows from the uniform degree-two bound for the full coherent integral on the compact hopping interval, after factoring out the two clover coefficient norms. It retains the same-slice contact convention. For every real phase $\theta$ the Hermitian part of $e^{\mathrm i\theta}\Pi\widehat O(U)$ is bounded above by this same scalar times the identity, since parity has norm one; the nonnormal case is included. Take the positive normalized trace in the two-antiperiodic-direction theory, then use Cauchy–Schwarz in its positive one-slice gauge marginal to bound the product of the two absolute clover coefficients by $Cg^2$ using the uniform magnetic estimate in this quantization. Thus each divided Hilbert–Schmidt norm square is at most $C(Z_2/Z_1)g^2$, and

$$
 |\langle A(x)B(y)\rangle_{\mathrm{AP}_0}|\le C\frac{Z_2}{Z_1}g^2
 \qquad(3\le d\le N-3).
$$

This holds at arbitrary relative spatial positions. The right and left norm squares choose their transverse $j$ separately, which permits different clover planes even when the original pair is not jointly on any rotated spatial slice. Summing the fixed number of planes and spin coefficients gives the corresponding bound for full local currents or $\chi$ probes. Division by $g^2$ gives the doubly canonical bound in this convention; a spatial or temporal summation carries its actual source coefficient norms. Uniform boundedness of $Z_2/Z_1$ on a trajectory is a sufficient hypothesis. The argument alone neither establishes this ratio bound at all signed masses nor yields a lower bound or a continuum Ward limit for the separated pair.

## Reflection and replication with three changes of spin sign

Let $Z_s$ be a canonical signed-mass partition with exactly $s$ antiperiodic coordinate directions on the common $N^4$ torus, $1\le s\le4$. The value is independent of the choices of the $s$ axes by the spin lift of hypercubic symmetry. Quantization along a previously periodic axis gives $Z_s$ as its parity trace and $Z_{s+1}$ as its ordinary positive thermal trace. Quantizing instead along an already antiperiodic axis proves $Z_s>0$. Thus $1\le Z_{s+1}/Z_s$. All four spin structures in this paragraph retain the same canonical Berezin orientation and hopping-field Jacobian.

Take $h=4$ and represent each one-clover, one-gluino field by a strip of $h$ transfer steps centered at its gluino. All its occupied links lie strictly inside the strip (the clover extends at most one coordinate step from its center). The kernel is the original two-step insertion bordered by one unmarked transfer at each end. Reflection of the entire strip takes the Hilbert adjoint and reverses the order of the complete Grassmann polynomial. Linear spin factors and signs may change under reflection; each mark remains a single row with its original clover norm. The statement also applies to a strip containing many translated marks in directions transverse to its time. The exact same-slice source is formed from the complete ordered product, using the coincident-source map. For fixed cutoff these compact integral kernels are Hilbert–Schmidt on the physical transfer space.

First suppose $8\mid N$ and let $p=N/h$ be even. For two original marks at separation $h\le d\le N-h$, trace Hölder gives

$$
 \frac{|\operatorname{Tr}(W_A T^{d-h}W_B T^{N-d-h})|}{Z_1}
 \le\left(\frac{\operatorname{Tr}|W_A|^p}{Z_1}\right)^{1/p}
      \left(\frac{\operatorname{Tr}|W_B|^p}{Z_1}\right)^{1/p}.
$$

Use exponent $N/a$ on a gap of $a>0$ steps, with the identity for zero gap. The Schatten powers of the gaps provide $Z_1^{1-2/p}$. The identity $\operatorname{Tr}|W|^p=\operatorname{Tr}(W^\dagger W)^{p/2}$ is the genuine alternating array of $p$ reflected strips in the completed spin-preserving original-time trace. All marks from this array share their original spatial coordinates. In a fresh spatial direction they occupy a single centered width-four strip, including when their particular plane contains that direction. For an array $A$ confined to this new strip, on the corresponding physical transfer space its current boundary is periodic. The exact numerator is $\operatorname{Tr}(\Pi W T^{N-h})$, up to any fixed sign from the external ordering. Taking Schatten Hölder and leaving the parity unitary on the exterior gives

$$
 \frac{|\operatorname{Tr}(\Pi W T^{N-h})|}{Z_s}
 \le\frac{Z_{s+1}}{Z_s}
 \left(\frac{\operatorname{Tr}|W|^p}{Z_{s+1}}\right)^{1/p}.
$$

The new marked trace is now ordinary along that direction. Previously changed spin signs remain in the spatial shifts of each new transfer. Repeat through all three spatial axes. The costs for each of the original two source marks are $(Z_{j+1}/Z_j)^{1/p^j}$ for $j=1,2,3$.

For general $N\ge8$ one uses $M$, the largest power of two at most $N/h$. The earlier Hilbert–Schmidt split gives norm squares $\operatorname{Tr}(W T^{d-h}W^\dagger T^{N-d-h})$ or the version with adjoints interchanged. In a positive transfer eigenbasis the first equals

$$
 \sum_{r,s,\,\mathrm{transfer\ states}}|W_{rs}|^2\lambda_s^{d-h}\lambda_r^{N-d-h}.
$$

This is log convex in $d$ by Hölder; its maximum on $[h,N-h]$ is at an endpoint. At those endpoints one gets an adjacent length-$2h$ strip $WW^\dagger$ or $W^\dagger W$, with all other steps unmarked. For any current marked strip of length $L$ and kernel $B$, $2L\le N$, Cauchy–Schwarz on $T^{N/2}$ and $T^{N/2-L}B$ gives

$$
 |\operatorname{Tr}(B T^{N-L})|^2\le Z\operatorname{Tr}(BB^\dagger T^{N-2L}).
$$

For the first doubling in a newly chosen periodic direction apply this same bound with $\Pi T^{N/2}$ in the first factor. Its squared norm is the ordinary $Z_{s+1}$, whereas the starting expectation was divided by $Z_s$. This produces exactly one $Z_{s+1}/Z_s$ before the successive square roots in that axis. Subsequent doublings are ordinary until the strip contains $M$ copies in that direction. The unmarked gap $N-Mh$ is nonnegative and the separation of the first and last centers across it is at least $h$. The same argument applies independently to each of the two initial norms; taking a maximum over the two initial endpoint arrangements does not affect the estimate.

After the four directions there are $M^4$ marks (or $p^4$ in the exact Hölder construction) in a partition with four antiperiodic signs. Their occupied sites are distinct and their respective clover supports disjoint. At fixed gauge links divide out the original clover norm at each mark, taking a zero row if the norm vanishes. The remaining row matrix $R$ has operator norm bounded by an absolute constant because its rows live on different sites, the canonical spin factors are bounded, and reflections change them by fixed unitary spin lifts and signs. The full unnormalized coefficient is the augmented Pfaffian of the skew matrix with diagonal blocks $CD_W,0$ and off-diagonal blocks $R^T,-R$ (up to the unit Berezin orientation and the specified ordering sign). Its norm is at most $9+C$ and its dimension at most $13V$, hence its absolute value at most $C_0^V$; no inverse at kernel configurations and no factorial Wick bound is used.

For each mark, Cauchy–Schwarz gives $|F|^2\le2\sum_{p\,\mathrm{its\ leaves}}(1-\operatorname{tr}U_p/2)$. The four leaf plaquettes belonging to distinct marks form disjoint sets. Using half of the Wilson exponential to bound their product therefore yields $(C/\sqrt\beta)^{M^4}$. The remaining integral is at most $C_0^V Z_{\rm gauge}(\beta/2)$, with $Z_{\rm gauge}(\beta/2)\le2^{9V}Z_{\rm gauge}(\beta)$ by the six pure-gauge kinetic comparisons. The original all-antiperiodic denominator is at least $c^V Z_{\rm gauge}(\beta)$. Taking its $1/M^4$ root costs at most a fixed constant since $V/M^4\le(2h)^4$. It follows that for any two fixed current components, at arbitrary spatial positions and admissible original-time separation,

$$
 \frac{|\langle A(x)B(y)\rangle_{\mathrm{AP}_0}|}{g^2}
 \le C\prod_{j=1}^3\left(\frac{Z_{j+1}}{Z_j}\right)^{2/M^j}
 \le C\left(\frac{Z_4}{Z_1}\right)^{2/M}
 \le C\left(\frac{Z_4}{Z_1}\right)^{16/N}.
$$

On $8\mid N$ the Hölder version gives the middle exponent $2/p=8/N$. For a fixed number of old-time-disjoint marks under exact tiling, initial multi-factor Schatten Hölder and the subsequent one-mark replications give one spin-ratio cost per mark and one power of $g$ per mark. This is a sufficient bound for the physical-time-separated currents if $\log(Z_4/Z_1)=O(N)$; it does not infer that finite-size free-energy estimate on the interacting trajectory.

## Two spatial cuts and the missing spin free energy

Keep a positive physical time direction already antiperiodic. In a *different*, initially periodic direction insert two parallel cuts at distance $\lfloor N/2\rfloor$. On the first cut multiply the two directed Majorana spatial hops by $a\in[-1,1]$, and on the second by $b\in[-1,1]$. The backward hop is the adjoint of the same weighted shift as the forward hop; temporal hops, gauge weights and masses are unchanged. The real spatial shifts remain contractions, hence $1-6\kappa\le B_\kappa\le1+6\kappa$, $A^T=-A$, and $\|A\|\le6\kappa$ for the one-slice transfer construction. In canonical units $(m+4)(1-6\kappa)=1+m$. Its Fock density and physical thermal partition $Z(a,b)$ remain strictly positive throughout the interpolation, with the previous uniform bounds for fixed-degree coherent source rows. Both cuts are constant in physical time, and gauge covariance is preserved.

Changing the sign of each Majorana field on the intervening spatial slab toggles both cuts. Its Berezin Jacobian is one since there are twelve coordinates per site. With the remaining spin signs fixed, $Z(1,1)=Z(-1,-1)=Z_P$ and $Z(1,-1)=Z(-1,1)=Z_A$ are the partitions before and after flipping this spatial direction. Let $h_x$ be the bare derivative of the Majorana bilinear action with respect to the weight on the crossing bond $x$. Its coefficient has uniformly bounded spin and adjoint norm. The mixed bare-action derivative vanishes. Compact Berezin differentiation gives exactly

$$
 \log\frac{Z_A}{Z_P}=-\frac12\int_{-1}^{1}\!da\int_{-1}^{1}\!db
 \sum_{\substack{x\,\mathrm{first\ cut}\\y\,\mathrm{second\ cut}}}
 [\langle h_xh_y\rangle_{a,b}-\langle h_x\rangle_{a,b}\langle h_y\rangle_{a,b}].
$$

The sign is the rectangular increment of $\log Z(a,b)$, equal to $2(\log Z_P-\log Z_A)$. Kernels of the original Dirac matrix at particular link fields cause no division: the numerator source is the complete polynomial minor. For equal original-time source slices one must map the entire four-gluino polynomial at once, with its original order. Each individual $h_x$ is a gauge-invariant bounded-coefficient two-gluino insertion on a single physical slice, giving $|\partial_a\log Z|,|\partial_b\log Z|\le CN^3$ on the whole square. The consequent unconditional bound on the individual spin free-energy change is $O(N^3)$. Each of the two cuts contains $N^3$ spacetime bonds. A bound $O(N^{-5})$ on the signed average over their $N^6$ pairs and over the parameter square yields $\log(Z_A/Z_P)=O(N)$. A bound on the corresponding average of absolute connected correlations suffices as well. Summing three flips yields the hypothesis of the replication estimate. The required connected bound has not been established by the uniform norms of the individual insertions.

# Plaquette tails and arbitrary fixed curvature moments

Independent derivation by OpenAI Codex. Use the compact isotropic $SU(2)$ Wilson theory of [the source estimate](../wilson_temporal_clover_sources/README.md), $\beta=4/g^2$, $V=N^4$, $|m|\le1/2592$, and $N\ge3$. Write $u_p=1-\operatorname{tr}_{\mathbf2}U_p/2\in[0,2]$ for a plaquette. Write $\langle\cdot\rangle_4$ for the normalized oriented gauge functional with antiperiodic fermions in all four directions. The gluino mass is unchanged when changing spin structures. Along any coordinate axis this theory has ordinary positive transfer $T=MKM$, with $M=(vF_{\rm can})^{1/2}$ and real symmetric Wilson gauge kernel $K$, on the physical gauge–Fock Hilbert space. The spatial antiperiodic spin signs are real unitary signs in the spatial Wilson shifts and preserve the slice proof. The positive thermal trace is the gauge-projected trace including the temporal holonomy. The all-antiperiodic spin structure is preserved by axis permutation and reflection, up to moving the flat spatial sign seams by a change of gluino variables.

**Replication in one axis.** First assume $N\in6\mathbb N$ and set $n=N/3$, which is even. In temporal gauge a spatial plaquette test multiplies the spatial configuration on its slice; a temporal plaquette test multiplies the scalar gauge kernel on that transition by its value at the two spatial configurations. These descriptions hold for real bounded indicators. Let $O$ be a product of plaquette indicators supported strictly inside three consecutive steps in the chosen direction. Write $A$ for the corresponding three-step transfer, with the ordinary $M$ on both outer ends. Each factor in $A$ is gauge covariant under the residual spatial gauge group; for a temporal plaquette the kernel multiplier is the real fundamental trace of a closed loop. Thus $A$ restricts to the invariant space. Reversing the order, taking the Fock adjoint and interchanging kernel arguments carries each marked plaquette to its geometric reflection. In particular $A^\dagger$ is the transfer of the reflected slab. The finite-cutoff gauge kernels are square integrable, also with the bounded multipliers. Slice Fock matrices are bounded at fixed cutoff, so the marked transfer is in Schatten class $n\ge2$.

Schatten Hölder with exponents $n,n/(n-1)$ gives the following identity and inequality for unnormalized traces on the invariant space:

$$
|\operatorname{Tr}(AT^{N-3})|^n
\le (\operatorname{Tr}[(A^\dagger A)^{n/2}])
        (\operatorname{Tr} T^N)^{n-1}.
$$

Indeed $(N-3)n/(n-1)=N$. The first trace is the original oriented integral with $n$ copies of $O$ alternately reflected in consecutive three-step slabs. In particular it is nonnegative. Dividing by $(\operatorname{Tr}T^N)^n$ proves the normalized bound. The estimate needs no pointwise sign for the spacetime Pfaffian.

**Four axes.** Translate the starting plaquette so all its vertices are in $[1,2]^4$ inside the box $[0,3]^4$. Replicate the event $u_p\ge t$ in one axis, then in each remaining axis. Before each step all the existing marks are still strictly interior to $[0,3]$ in that axis. Quaternion traces are invariant under reversal. There is one marked plaquette of the same plane orientation in each translated three-step box, so there are $n^4=V/81$ distinct plaquettes in the final integral. This gives

$$
|\langle\mathbf1_{\{u_p\ge t\}}\rangle_4|^{V/81}
\le \left\langle\prod_{q\,\mathrm{marked\ plaquettes}}
         \mathbf1_{\{u_q\ge t\}}\right\rangle_4 .
$$

On its support $\sum_{q\,\mathrm{marked\ plaquettes}}u_q\ge tV/81$. The absolute Pfaffian is at most $9^{6V}$. Halving the pure coupling in that one orientation costs at most $2^{3V/2}$ in partition ratio by the [pure kinetic comparison](../wilson_signed_magnetic_contact/README.md). The all-antiperiodic Wilson partition is at least $[e^{-18}(1-1/2592)^6]^V Z_{\rm g}$ by the same slice Fock congruence, valid for every spatial spin sign. Consequently, with $D=\log(9^6e^{18}(1-1/2592)^{-6})$,

$$
|\langle\mathbf1_{\{u_p\ge t\}}\rangle_4|
\le \exp\{81(D+\tfrac32\log2)-\beta t/2\},\qquad 0\le t\le2.
$$

**Every period $N\ge3$.** For an $L$-step marked block $A$ and $2L\le N$, Hilbert–Schmidt Cauchy–Schwarz with $X=T^{(N-2L)/2}A$ and $Y=T^{N/2}$ gives

$$
|\operatorname{Tr}(AT^{N-L})|^2
  \le (\operatorname{Tr}T^N)\operatorname{Tr}(AA^\dagger T^{N-2L}).
$$

The fractional powers occur only in this scalar-product proof. The new numerator has two adjacent geometrically reflected marked blocks of combined integral length $2L$, with $N-2L$ unmarked steps. Begin with $L=3$ and stop at the unique $L=3\cdot 2^k\le N<2L$. This produces $2^k$ copies in one axis; repeat in the remaining three axes. The $(2^k)^4$ distinct marked plaquettes have density strictly greater than $6^{-4}$ in the whole lattice. For $3\le N<6$ the starting plaquette already has that density; its absolute expectation is bounded directly by the absolute spacetime numerator. The same pure comparison gives the preceding tail bound on every period with $81$ replaced by $6^4$. The integrals and source consequences below then apply on every period with the same replacement, including $N=3^J$ for positive integer $J$. The factor $81$ remains available on multiples of six.

**Return to the original absolute vacuum.** Write $P_{\mathrm{abs},1}$ and $P_{\mathrm{abs},4}$ for the vacuum probabilities at the original and the all-antiperiodic spins. On the common geometric event $G$ from [the spin comparison, §5](../wilson_compact_ward_root/README.md), both orientations are positive, both bad probabilities are at most $\eta$, and the ratio of their unnormalized densities on $G$ is in $[e^{-E_N},e^{E_N}]$. For every measurable event $B$, conditioning gives

$$
P_{\mathrm{abs},1}(B)\le \eta+e^{2E_N}P_{\mathrm{abs},4}(B\mid G)
\le \eta+\frac{e^{2E_N}}{1-\eta}
       \bigl(|\langle\mathbf1_B\rangle_4|+\eta\bigr).
$$

In the last step subtract the signed bad contribution and use $0<Z_4/Z_{\rm abs,4}\le1$. Therefore, for every real $h>0$, integration in $t$ gives

$$
\mathbb E_{\mathrm{abs},1} u_p^h\le
2^h\eta\left(1+\frac{e^{2E_N}}{1-\eta}\right)
+\frac{e^{2E_N+81(D+\frac32\log2)}}{1-\eta}
           \Gamma(h+1)(2/\beta)^h.
$$

For fixed $s>0$, $|F_{\mu\nu}|\le\frac12\sum_{p\,\mathrm{leaves}}\sqrt{2u_p}$, so its $s$th moment is bounded by a constant depending on $s$ times the sum of the four $u_p^{s/2}$ expectations. For $s\le1$ this uses subadditivity; for $s>1$ it uses the scalar Hölder inequality. In the running regime $g^2=K_0/\log N$, $m+u\ge c u^2$ for fixed $K_0,c>0$, $E_N$ is bounded and $\eta/g^s$ tends to zero for each fixed $s$. Thus all fixed clover moments obey $\mathbb E_{\mathrm{abs},1}|F_{\mu\nu}|^s\le C_sg^s$. Hölder with exponent $s$ for each of $s$ factors yields the corresponding power $g^s$ for any prescribed integer $s\ge1$ and arbitrary clover centers, including coincidences. The site-row bound in [the heat audit](heat_review.md) applies on $G$; the bare-coordinate exceptional mass is controlled before multiplying by the bounded unrescaled curvature factors. Consequently every fixed complete local source coefficient with $s$ clovers stays bounded after dividing by $g^s$, also with bounded gauge spectators. If the gluino rows form two odd disjoint clusters, the same source estimate retains the distance exponential for each matching and each bare coordinate minor. These statements concern local cutoff coefficients on the specified periods and mass window.

**Arbitrary real exponential parameter below threshold.** For $0<\theta<1/2$ integrate the tail against $\theta\beta e^{\theta\beta t}$. On the running sequence this gives

$$
\mathbb E_{\mathrm{abs},1} e^{\theta\beta u_p}
\le 1+\frac{e^{2E_N+6^4(D+\frac32\log2)}}{1-\eta}\frac{\theta}{1/2-\theta}
+(e^{2\theta\beta}-1)\eta\left(1+\frac{e^{2E_N}}{1-\eta}\right).
$$

For fixed $K_0,c,\theta$ the last term tends to zero. The clover satisfies $|F_{\mu\nu}|^2\le 2\sum_{p\,\mathrm{leaves}}u_p$. Convexity bounds $e^{\theta\beta |F_{\mu\nu}|^2/8}$ by the average of the four exponentials in the display.

**Uniform signed composite fields at all masses for the all-antiperiodic spin.** Let $O$ be a gauge-invariant fixed local polynomial. Its support, including all clover leaves, fits strictly inside a cube of a fixed side $L$. Each summand contains a fixed number of local Majorana rows, bounded color and spin coefficients, and $s$ clover factors. The factors can multiply the rows or be contracted separately. For $N\ge L$, apply the doubling proof to the full three- or many-step marked transfer, replacing its initial length three by $L$. Coincident gluino rows on each slice must use the joint Berezin source. Its Fock adjoint gives the reflected Grassmann product with order reversal and the fixed spin reflection on each row. This follows from the exact [coherent source map, Eqs. (4), (8)–(10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md). In temporal gauge each temporal clover leaf is a function of the two consecutive spatial configurations, so expanding its four leaves retains the same adjoint relation. Reflection multiplies fermionic rows by a fixed unitary spin matrix and moves or reverses plaquettes. Whole blocks are gauge invariant, hence give physical trace operators. The normalized expectation raised to power $M$ in absolute value is bounded by the absolute numerator of the replicated $M$ blocks divided by $Z_4$. Their link supports are disjoint and $M>V/(2L)^4$.

For a single replicated term with $2k$ Grassmann rows $R$, the absolute complete minor at arbitrary links is bounded by $9^{6V-k}\prod_{j\,\mathrm{rows}}\|R_j\|$. Indeed linearly dependent rows give zero. Otherwise choose a unitary change of the complex Grassmann coordinates so the rows span the first $2k$ coordinate covectors. Their top exterior product then has modulus $\det(RR^\dagger)^{1/2}\le\prod_j\|R_j\|$. Berezin integration in the other coordinates yields precisely the Pfaffian of the compression of the skew matrix $CD_W(m)$ to those coordinates, with modulus at most $9^{6V-k}$ since $\|CD_W(m)\|\le9$. The Berezin Jacobian and the orienting $\operatorname{Pf}(C)$ have modulus one. Odd total degree and degrees exceeding $12V$ give zero. This bound has no factorial in $k$, which can grow with the number of replicated blocks.

For a marked block let $a$ be the sum of the deficiencies of its distinct plaquettes. The product of its $s$ curvature factors is bounded by $C_O a^{s/2}$; the finite number of contraction terms per initial source contributes only $C_O^M$ after replication. Since the marked blocks are disjoint, spending half their Wilson action independently and retaining the pure action at half coupling gives

$$
a^{s/2}e^{-\beta a/2}\le (s/(e\beta))^{s/2},\qquad
|\langle O\rangle_4|^M\le
e^{(D+9\log2)V}\left[C_O (s/(e\beta))^{s/2}\right]^M.
$$

For $s=0$ the cost in parentheses is one. The pure partition ratio with six halved orientation couplings is bounded by $2^{9V}$ as above. Taking the root proves $|\langle O\rangle_4|\le C_{O,L}g^s$ uniformly for $N\ge L$, every real $|m|\le1/2592$ and $0<g\le1$. This is a bound on the original gauge **integral after cancellation** at this alternate spin boundary condition. The block side is held fixed in lattice units.

**Two local clusters at arbitrary separation in the all-antiperiodic spin.** Suppose both clusters fit cubes of the same fixed side $L$, enlarging one side bound if necessary. If an axis separates the projections of the two cubes, quantize in that axis. Use marked $L$-step blocks $A,B$ and let $p,q\ge0$ be the intervening unmarked gap lengths, $p+q=N-2L$. The squared absolute trace obeys

$$
|\operatorname{Tr}(A T^p B T^q)|^2\le
\operatorname{Tr}(A T^p A^\dagger T^q)\,
\operatorname{Tr}(B^\dagger T^p B T^q).
$$

This is Hilbert–Schmidt Cauchy–Schwarz for $T^{q/2}AT^{p/2}$ and $T^{q/2}B^\dagger T^{p/2}$. At fixed $p+q$, the first positive factor is log convex in $p$: in the spectral basis of $T$ it is the sum of $|A_{ij}|^2\lambda_j^p\lambda_i^{p+q-p}$ for transfer eigenvalues $\lambda_i,\lambda_j$. Hölder bounds it by its maximal endpoint. The same holds for the second factor. Each endpoint brings two reflected copies of the same source into adjacent slabs. Their joint bounding box has side at most $2L$ plus a fixed margin and contains twice the number of clovers of its original source. Applying the local composite theorem to each endpoint and taking the square root gives $|\langle O_1(x)O_2(y)\rangle_4|\le C g^{s_1+s_2}$ for $s_1,s_2$ clovers respectively, independently of separation, throughout the signed mass range. If all four projections overlap, both fixed supports lie inside a common bounded box for sufficiently large $N$, handled by the local theorem. No absolute gauge-integrated bound at arbitrary signed mass or renormalized global SUSY Ward cancellation is proved by this trace estimate.

**Arbitrary finite clusters on a common period subsequence.** For $k$ gauge-invariant local fields of definite fermion parity and fixed support, take an integer $h$ larger than the sum of their coordinate support diameters plus $2k$ in every axis. On $2h\mid N$ the block boundaries can be translated independently along each axis to avoid every support: each coordinate support excludes at most its diameter plus one residues modulo $h$. Each field is then strictly inside a side-$h$ block. Different fields may occupy the same block. Let $n=N/h$, an even integer. In one transfer axis denote the successive marked or empty slabs by $A_1,\ldots,A_n$. Multilinear Schatten Hölder gives

$$
\frac{|\operatorname{Tr}(A_1\cdots A_n)|}{Z_4}
\le\prod_{j\,\mathrm{slabs}}
  \left(\frac{\operatorname{Tr}[(A_j^\dagger A_j)^{n/2}]}{Z_4}\right)^{1/n}.
$$

Each factor replicates only that slab by alternating reflection. Repeat in each remaining axis. In the reordering of disjoint homogeneous Grassmann blocks, a permutation sign has absolute value one. Each final factor depends on one original side-$h$ block and repeats just its contents by reflection over the whole lattice. Empty factors equal one. Each nonempty factor (including its final exponent $1/n^4$) is bounded by $C g^{s_{\rm block}}$ by the replicated-minor and pure action estimate. At most $k$ factors are nonempty. Thus the uniform bound for a prescribed finite number of fields with all $s$ curvature factors divided by $g^s$ allows arbitrary positions on this period subsequence and all masses in the original signed interval, for the normalized oriented all-antiperiodic law. The constant depends on the initial fields and $h$, independently of their separations and $N$. These bounds concern fields in lattice units; the powers of lattice spacing and test-function sums required for physical continuum distributions remain unbounded by this argument.

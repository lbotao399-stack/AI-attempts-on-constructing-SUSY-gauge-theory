# Fixing the actual adjoint temporal links in the October output

Issue 149, Wilson–Majorana B08. Li Botao, human operator. Calculation by OpenAI Codex on `b591a887ac5741c673c4fed0bc8a63ef9850f7c1`. In the [original temporal observation](observed_temporal_holonomies.md) prescribe the adjoint rotation of every last temporal bond, independently in each history. Use product Haar probability on $SO(3)$ for these rotations. The spatial output bonds, the original fine fields and all the frame and bond tags are integrated. Write $R_i$ for the ordered product of the prescribed rotations on temporal cycle $i$, $P_i$ for its predicted fundamental product, $n$ for the last side and $z$ for the last stiffness.

**Disintegration.** On each temporal bond its two fundamental lifts have equal Haar weights. For a gauge-invariant fine mark the raw temporal assignments enter through their cycle products by the original [forest gauge calculation](observed_temporal_holonomies.md). On each cycle exactly half the lift assignments give each sign of its lifted product $T_i$. The choices on different cycles are independent. The resulting weight per cycle before conjugation averaging is exactly
$$
 \tfrac12\big[K_z^{*n}(T_iP_i^{-1})+K_z^{*n}(-T_iP_i^{-1})\big].
$$
Here $K_z$ is the original centered bond density and the power denotes Haar convolution. All coarse root gauges lift independently to fine gauges. Conjugating the prescribed products at the distinct roots therefore preserves each full marked integral. Averaging over these root gauges gives the following product weight inside it:
$$
 \prod_{i\;\mathrm{temporal\ cycles}}\left[
  1+\sum_{\substack{j\ge3,\ j\ {\rm odd}\\\mathrm{irreducible\ dimensions}}}
   \left(\frac{I_j(z)}{I_1(z)}\right)^n
   \chi_j(T_i)\overline{\chi_j(P_i)}\right].                                 \tag{1}
$$
In (1), $\chi_j$ is the dimension-$j$ $SU(2)$ character and $I_j$ the modified Bessel function. Indeed a sign change multiplies the character by $(-1)^{j-1}$, and the conjugation integral of $j\chi_j(TP^{-1})$ is $\chi_j(T)\overline{\chi_j(P)}$. At zero stiffness the weight is exactly one. All formulas extend continuously to every prescribed rotation, including the identity.

**Before mixing.** Each convolution symmetrized over the two lifts attains its maximum at the identity because all surviving character coefficients are nonnegative. Choose the lift of $T_iP_i^{-1}$ whose class angle $\vartheta$ is at most $\pi/2$. For either central endpoint $I$ or $-I$ use the [ordered bridge change of variables](observed_temporal_holonomies.md). Both bridge laws are invariant under simultaneous conjugation, so the linear imaginary-quaternion term in the logarithmic weight change has mean zero in each. Jensen bounds each translated density below by its central value times $\exp[-nz(1-\cos(\vartheta/n))]$. Adding the two inequalities and multiplying over the $n^3$ cycles bounds the logarithm of the maximum-to-minimum weight ratio by
$$
 n^4z\bigl[1-\cos(\pi/(2n))\bigr]\le \pi^2zn^2/8 .                         \tag{2}
$$

**At the physical time.** Put $\beta=4\log N/K$ for fixed $K>0$, $t=N/3$, and use the even mesobox refinements, $-b/\beta\le m\le0$, $0\le b<b_{\rm pole}$, of the [separated-cofactor estimate](observed_temporal_holonomies.md). Suppose both last sides obey $n\ge\gamma N$ with $\gamma>0$ and $z\le C\beta$, $C>0$. Let $B$ be the original fitting numerator or determinant in its own signed vacuum units, and $B_{\rm adj}$ the same normalized readout at the prescribed adjoint links. Uniformly in these assignments,
$$
 \limsup_{N\to\infty}\frac{\beta}{N}\log|B_{\rm adj}-B|
 \le -\frac{2(b_{\rm pole}-b)}{3}-\frac{4\gamma}{C}.                          \tag{3}
$$
If $\operatorname{tr}R_i=0$ on every cycle of both histories, replace $4\gamma/C$ by $12\gamma/C$. These rotation matrices have angle $2\pi/3$ in $SO(3)$.

For the proof, in the notation of [the powered-cycle comparison](observed_powered_temporal_cycles.md), $A_d(z)$ is the sum of $\operatorname{arsinh}((2j+1)/(2z))$ over consecutive Bessel orders $1\le j<d$. For each fixed $d$, $\beta A_d(C\beta)\to(d^2-1)/(2C)$. Since $|\chi_j|\le j$, the per-cycle tail from $d$ is bounded by $e^{-n A_d(C\beta)}$ times $\sum_{l\ge0}(d+l)^2 e^{-nl\operatorname{arsinh}((2d+1)/(2C\beta))}$, with $l$ indexing consecutive Bessel orders. This last factor is bounded for $n\ge\gamma N$. The first retained nonconstant mode is $d=3$. For trace-zero rotations use
$$
 \chi_3(T_i)=\operatorname{tr}R_i,\qquad
 \chi_5(T_i)=(\operatorname{tr}R_i)^2-\operatorname{tr}R_i-1=-1
 \quad (\operatorname{tr}R_i=0),
$$
so the first possible mode is $d=5$. These character identities follow from the three-dimensional tensor square $3\otimes3=1\oplus3\oplus5$. The product over both histories has at most $2N^3$ factors; its supremum error from one has upper logarithmic rate $-\gamma(d^2-1)/(2C)$ at speed $N/\beta$. At the same speed the original absolute two-history integrand divided by its signed vacuum product has upper rate $-2(b_{\rm pole}-b)/3$ by the separated-cofactor theorem. The absolute-to-signed vacuum ratio tends to one on this strip. Applying the product error to both the raw fitting and vacuum integrals gives (3) by the [normalized comparison inequality](observed_temporal_holonomies.md). A relative sign conclusion at $N/3$ requires a lower bound on the unrestricted signed observable in these units.

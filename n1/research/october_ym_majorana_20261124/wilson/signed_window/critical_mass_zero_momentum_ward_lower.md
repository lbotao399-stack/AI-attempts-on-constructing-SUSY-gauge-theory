# Zero spatial momentum Ward denominators at every prescribed vanishing Wilson mass

Use the full [reflected Wilson mass spinor and two point-split current divergences](reflected_physical_ward_gram.md) on the $N^4$ thermal lattice at $g^2=K/\log N$, $K>0$. Sum each source with spatial profile $N^{-3/2}$ and use its original $1/g$-normalized clovers. The two sums equal a single spatial sum against a point by translation invariance. For **every prescribed** real mass sequence $m_N\to0$, the resulting signed three-by-three Gram $G_N(t;m_N)$ satisfies

$$
 \lim_{N\to\infty}\frac1{N^4}
 \sup_{0\le t\le N-2d}\max_{j\;\mathrm{Gram\ eigenvalues}}
       |\log\lambda_j(G_N(t;m_N))|=0.                              \tag{1}
$$

Here $t$ counts empty fine steps, $d$ is a fixed common padded source duration, and the actual thermal partition is used at every gap. The same result holds for the point-local reflected Gram and the two positive temporal parity norms of the full unsplit mass spinor at zero spatial momentum. Thus its PR75 mass column $c_2$ at $t=N/3$ has zero pressure cost at every prescribed negative coefficient $m_N=-b g^2$. The lower bound in (1) allows a decrease faster than every power of $N$. The sign of the Ward mass numerator and the power-law lower in H5 require additional estimates.

**Short-gap test.** Use mass $m=m_N$ on the two entire padded source intervals and a fixed positive exterior mass $\mu$ elsewhere, as in the [exterior-mass test](critical_mass_full_reflected_ward_rank.md). Both empty gaps are positive; fix the shorter empty gap $s\ge2$ independently of $N$, and write $n=N-2d-s$ for the other. All open source kernels $A(m)$ use the original physical Hilbert space and electric cuts. At every sufficiently small fixed $\mu>0$ the normalized auxiliary Gram has a strictly positive uniform lower bound $c_0$ for all large $N$ on the chosen mass sequence. Here $c_0$ may even be chosen fixed for all sufficiently small $\mu$, with the threshold in $N$ depending on $\mu$.

For detail, the [zero-momentum convergence argument](critical_mass_projected_ward_slope_window.md) first uses the deterministic gap at fixed $\mu$ to sum the exponentially decaying inverse over all spatial displacements, with uniform second clover moments. At limiting marked mass zero the subsequent $\mu\downarrow0$ sum is dominated by $C(1+|\mathbf x|)^{-4}$ from the four-dimensional Maxwell curvature against the bounded flat layered Dirac kernel. Finite shifts of clovers, split links and backward differences preserve both arguments. At exactly zero spatial momentum the two distinct free momentum centers of [the three-column spin test, equation (4)](reflected_physical_ward_gram.md) have opposite photon and gluino spatial momenta. The amplitude relation there forces the mass coefficient plus $w(s')$ times the supercurrent coefficient to vanish, with $w(s')=(1-\cos s')^2/(2-\cos s')$ strictly increasing in the momentum magnitude $s'$. The other two amplitudes are independent at each center. Continuity on the three-dimensional momentum surface $(\mathbf q,-\mathbf q)$ gives positive measure to two small patches, hence a strictly positive full free Gram. The point-local and two parity tests were established in the cited proofs. This verifies the asserted short-gap lower in all cases, equally for any unit vector of source coefficients.

**Uniform norms on the common electric cut.** Let $M=N^3$ and write $L_v$ for the positive neutral transfer at constant mass $v$, $\Lambda_v=\|L_v\|$, $Q_v=L_v/\Lambda_v$ and $z_v=\operatorname{Tr}Q_v^N$. The [positive Fock factor](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) gives on the same space

$$
 e^{-a}L_\mu\le L_m\le e^a L_\mu,\qquad a=C M|m-\mu|.              \tag{2}
$$

Indeed in the common eigenbasis of $B_m=B_\mu+(m-\mu)I$ each complementary occupation contributes a product of at most $6M$ one-particle ratios whose log magnitudes are at most $C|m-\mu|$, and the mass-independent pair shears preserve form order. Taking norms in (2) gives the same comparison for the top eigenvalues and $Q_\mu\le e^{2a}Q_m$. For both masses the [two-step thermal trace](arbitrary_physical_time_cuts.md) gives $\log\operatorname{Tr}Q_v^2\le C(M+\log(1+\beta))$ at $\beta=4/g^2$. Also $z_v\ge1$. Logarithmic convexity in the power therefore gives, for every fixed nonnegative $l$ and all large $N$,

$$
 \operatorname{Tr}Q_v^{N-l}/z_v\le e^{C_l M/N},\qquad
 z_v^{1/N}\le e^{CM/N}.                                             \tag{3}
$$

For each matched spin and unit source combination the padded operator obeys

$$
  \|A(m)\|\le N^{C_K}\,[\Lambda_m z_m^{1/N}]^d .                    \tag{4}
$$

Use the [cut factorization of every original corner](critical_mass_full_ward_energy_tail.md) with at least one extra neutral step on both outside ends. Each neutral half step has operator norm at most $Z_m^{1/(2N)}$ where $Z_m=\operatorname{Tr}L_m^N$. A half step carrying one unsaturated adjoint costs at most $Z_1^{1/(2N)}$ and $Z_1/Z_m\le\exp[C N(1+\beta+\log N)]$. The only unbounded generator on an elementary electric term is at an extreme next to neutral padding. Take the Schatten exponent $p=2N$ in the positive trace inequality of the cut proof. The [electric moment bound (2)](static_neutral_moments.md) gives

$$
 \|J_{\rm col} L_m^{1/2}\|\le\|J_{\rm col} L_m^{1/2}\|_{S_{2N}}
 \le C(1+\beta+2N)^2 Z_m^{1/(2N)} .
$$

The adjoint estimate handles the other orientation. Imaginary factors are absent. Every other multiplier, the $1/g$ factors and the finite clover sum cost at most a polynomial in $N$; the normalized spatial sum costs at most $N^{3/2}$ by the triangle inequality. Total transfer length is $d$ including the consumed half step. This proves (4) irrespective of the charge sector inside the original interval.

**Restricting both ends to original states.** Let $Z_{\rm test}$ be the positive auxiliary vacuum partition. Expanding its two equal empty-source intervals in an $L_\mu$ eigenbasis gives a sum of nonnegative squared matrix elements of $L_m^d$. Keep just equal exterior indices $i$. Scalar spectral Jensen and (2) give $\langle i|L_m^d|i\rangle\ge\langle i|L_m|i\rangle^d\ge e^{-da}\lambda_{\mu,i}^d$. Therefore $Z_{\rm test}\ge e^{-2da}\Lambda_\mu^N z_\mu$. Put $B=A(m)/\Lambda_\mu^d$. Its operator norm is at most $\exp[C_d(a+M/N+\log N)]$ by (2)–(4). The short-gap test above gives, summing over matched spin rows in the direct-sum Hilbert–Schmidt norm,

$$
 \|Q_\mu^{s/2} B Q_\mu^{n/2}\|_{S_2}
             \ge\sqrt{c_0 z_\mu}\,e^{-da}.                          \tag{5}
$$

Let $P$ project onto original eigenstates with $Q_m\ge e^{-D}$. From the one-step form comparison, $\|(I-P)Q_\mu^{1/2}\|^2\le e^{2a-D}$. Replacing $B$ by $PBP$ in (5) costs at most

$$
 C\, e^{a-D/2}\|B\|
 \big[(\operatorname{Tr}Q_\mu^n)^{1/2}
           +(\operatorname{Tr}Q_\mu^{n-1})^{1/2}\big] .
$$

For the lost left projection extract $Q_\mu^{1/2}$ from its short adjacent gap. For the right projection extract the same half step and use the Hilbert–Schmidt norm of the remaining $Q_\mu^{(n-1)/2}$. The finite spin sum costs only a constant. By (3), choose $D=C_d(1+a+M/N+\log N+|\log c_0|)$ so the error is at most half the right side of (5). Contractivity of $Q_\mu$ then gives $\|PBP\|_{S_2}^2\ge c_0 z_\mu e^{-2da}/4$. The projection has finite rank by compactness of $L_m$.

At **every** original empty gap use the positive spectral Gram, retaining just those incoming and outgoing states in $P$. Each normalized eigenvalue of $Q_m$ on them is at least $e^{-D}$. For the given unit source vector $v$ this yields

$$
 v^*G_N(t;m)v\ge
  z_m^{-1} e^{-(N-2d)D}(\Lambda_\mu/\Lambda_m)^{2d}
      c_0 z_\mu e^{-2da}/4 .                                        \tag{6}
$$

An upper bound at all gaps follows from (4) and (3). In the normalized original spectral sum apply the weighted arithmetic–geometric mean inequality to the two transfer eigenvalues with powers adding to $N-2d$. The two resulting endpoint traces are bounded by $\|A(m)\|^2\operatorname{Tr}L_m^{N-2d}$, with the finite spin multiplicity. Thus the log of the upper bound is at most $C_d(M/N+\log N)$. For the lower bound use $1\le z_\mu$, $\log z_m\le C M$, and (2). Equations (5)–(6) give a lower log bound $-C_d[NM|m-\mu|+M+N(\log N+|\log c_0|)]$. The constant multiplying $NM|m-\mu|$ is uniform for all sufficiently small fixed $\mu$. At fixed $\mu$, take the upper limit after dividing the absolute logs by $N^4$. The result is bounded by $C_d\mu$. Sending $\mu\downarrow0$ proves (1). Every use of form order in this comparison is at one transfer step or in scalar spectral Jensen.

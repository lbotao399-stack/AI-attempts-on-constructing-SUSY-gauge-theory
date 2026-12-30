# Minimal odd witness at side 20

[Replay and immutable inputs](RUN.md) · [Lean client](OddMinimal.lean) · [Integrated coefficient](MinimalCertificate.lean) · [Audited output](replay.txt)

At $N=20$, the exact signed Cartan lifts of **three** of the 28 odd labels have charged nullity one for **every real holonomy offset**. The first charged line has signed index $-1$. The actual adjoint has nullity two and signed chiral difference $-2$. The undivided ordered vacuum Pfaffian on these fields starts with a strictly positive linear term. For each of these three labels, at each real gauge parameter $\beta$ and every cohomologous external representative, the **integrated linear coefficient is strictly positive**. Whether it is the *leading* coefficient requires a further all-fields statement.

This is a finite mathematical certificate combining exact operator proofs, an explicit basis and rational interval calculations. The Lean client proves the implications from two **zero-offset** inequalities, `ScalarTest` and `TrialTest`. The signed-index conclusion also takes an elementary grading equation. The basis change and integer certificates establishing those inputs are proved below and in the linked notes with separate Python checks. They have not been imported as closed Lean proof terms. None of the inputs asserts a nullity, index, inverse estimate for the overlap, or a sign-function approximation.

## Fields and orientation

Use `actual_odd_cartan_witness` at `d091dda70d87269f13d7a7a43aacafcb099b07cf`. All sides equal 20. The bit order is $01,02,03,12,13,23$. [MatchingLines](MatchingLines.lean) checks the signed lift, the parity bit and all six magnetic commutation relations after permuting directions.

| `Matching` | Label | Nonzero upper entries | Ordered axes |
|---|---|---|---|
| `direct` | 100001 | $M_{01}=M_{23}=1$ | $0,1,2,3$ |
| `crossing` | 010010 | $M_{02}=-1,\ M_{13}=1$ | $2,0,1,3$ |
| `outside` | 001100 | $M_{03}=M_{12}=1$ | $0,3,1,2$ |

For coordinates $0\le x_i<20$, the fundamental half-angle is
$$
 s_i(x)=\frac{\alpha_i}{40}
 +\frac{\pi}{400}\left(\sum_{k<i}M_{ki}x_k
      -20[x_i=19]\sum_{k>i}M_{ik}x_k\right).
$$
Use $\operatorname{diag}(e^{-is},e^{is})$ in SU(2), center signs on simultaneous wraps in the external sheet, and four additional **negative fermion seams**. Correcting the face gives half-angle $\pi M_{ij}/400$. Its fundamental chord is below $1/120$, and the represented adjoint cap is $1/60$. The previous `magnetic_cap` and `recentered_witness` give the actual safe band and strict density. The AP factors are outside these links. In Pauli coordinates the charge columns are $(x+iy)/\sqrt2,(x-iy)/\sqrt2,z$ with phases $e^{-2is},e^{2is},1$. The first line contains $4\cdot20^4=640000$ complex coordinates. Its signed forward shifts are $T_i$. The opposite line has matching chiral multiplicities and the neutral AP line is invertible.

Let $\Gamma$ denote the grading and $\gamma_i$ the Hermitian gammas. The operator conventions in the frozen YM modules are
$$
 L=\sum_i(I-\operatorname{Re}T_i),\quad
 A=L-I+\sum_i\gamma_i(T_i-T_i^\dagger)/2,\quad H=\Gamma A,\quad
 R=|H|,\quad D=(I+\Gamma\,\mathrm{sign}\,H)/2,\quad E=D^\dagger D .
$$
Here $A$ is `WilsonFrame.H0` at negative Wilson mass one. Permuting both shifts and gammas in the displayed order preserves $A,H,D$ exactly by `perm_wilson`, `perm_hermitian` and `perm_overlap`. On each ordered plane $UV=qVU$ with $q=e^{-i\pi/200}$. The cross pairs commute.

## The two inputs to the Lean client

All constructions here are at $\alpha=0$. The scalar coordinate transform is given in [planes.md](planes.md) and tested on both signed lifts by [holonomy_review.py](holonomy_review.py). Each plane is a 400-component clock
$$
 Ue_k=e^{-i\theta k}e_k,\qquad Ve_k=e_{k+1\bmod400},\qquad \theta=\pi/200.
$$
For the negative lift in `crossing` the ascending pair $(0,2)$ first becomes $(U^\dagger,V)$. The ordered pair $(2,0)$ is therefore $(V,U^\dagger)$. It is unitarily equivalent to $(U,V)$ by the following direct argument. Start with the normalized constant vector $w$ in the clock coordinates, fixed by $V$. The columns $(U^\dagger)^k w$ have distinct eigenvalues $q^k$ under $V$, are orthonormal, and cycle after 400. This proves the required equivalence. [PlaneWeyl](PlaneWeyl.lean) gives a general finite orbit argument. The [independent holonomy review](holonomy_review.md) uses a different equivalent reduction, adjointing the first shift and negating its gamma. The spin selector agrees because $i\gamma_2\gamma_0=-i\gamma_0\gamma_2$.

Each indicated permutation $\sigma$ is even. A swap $(i,j)$ is implemented up to a common minus sign on all four gammas by conjugation with $(\gamma_i-\gamma_j)/\sqrt2$. Square it and use the Clifford relations. Composing an even number of these unitary factors yields $Q\gamma_iQ^\dagger=\gamma_{\sigma(i)}$ and $Q\Gamma Q^\dagger=\Gamma$. Use the product clock basis and spin columns $Qe_j$ in what follows. This is a spectral coordinate change only. The physical orientation stays fixed.

### Scalar gap

For $L_{\rm p}=2I-\operatorname{Re} U-\operatorname{Re} V$, exact tridiagonal inertia in [planes.py](planes.py) bounds the simple lowest eigenvalue between $0.0078$ and $0.0079$ and the next above $0.023$. Let $f$ be a normalized ground vector, $P$ the projection on $f\otimes f$, and $u=f\otimes f\otimes e_2$. This $u$ obeys $\Gamma u=-u$ by the actual grading. We have
$$
 L\ge0.0156 I+0.015(I-P)\quad\text{on scalar functions}.
$$
On spin, `spinSelector` is $p=\operatorname{diag}(1,1,0,2)$ by [SpinSelector](SpinSelector.lean). For every unit $w\perp u$, the scalar ground component has no $e_2$ part, so $\langle P\otimes I\rangle\le\langle p\rangle$. This gives precisely
$$
 \langle L\rangle\ge0.0156,\qquad \langle L\rangle\ge0.0306-0.015\langle p\rangle.
$$
These homogeneous bounds give `ScalarTest`. [SpinGap](SpinGap.lean), [LineGap](LineGap.lean) and [PlaneTransfer](PlaneTransfer.lean) also prove the tensor, spin and basis transfer for the original line in canonical coordinates, given the input one-plane inequalities and a basis satisfying the Laplacian identity. The rational inertia calculation and the specific coordinate changes above supply the external part.

### Two Wilson residuals

Choose a separate vector $v=g\otimes g\otimes e_2$ with $g_k=(127/128)^{k^2}$ for signed representatives $|k|\le32$ and zero elsewhere. Put $c=63/64$. This centers an estimate on $A$ and introduces no physical mass. Write
$$
 b_k=(2-\cos(k\theta)-1/128)g_k-\tfrac12(g_{k-1}+g_{k+1}),\qquad
 h_k=\tfrac12(g_{k-1}-g_{k+1})-\sin(k\theta)g_k .
$$
By `gamma_e2_01` and `gamma_e2_23`, $\gamma_1 e_2=i\gamma_0 e_2$ and $\gamma_3 e_2=i\gamma_2 e_2$. The two spin vectors $i\gamma_0 e_2,i\gamma_2 e_2$ are orthonormal and perpendicular to $e_2$. In these three spin directions $(A+cI)v$ has components $h\otimes g,g\otimes h,b\otimes g+g\otimes b$. The adjoint reverses the first two signs. Thus, with $X=|A+cI|^2+|A^\dagger+cI|^2$,
$$
 \frac{v^\dagger Xv}{\|v\|^2}
 \le \frac{8(\|b\|^2+\|h\|^2)}{\|g\|^2}
 \le 2775828\cdot10^{-12}<10^{-5}.
$$
The first inequality uses $\|x+y\|^2\le2(\|x\|^2+\|y\|^2)$. [trial.py](trial.py) sums integer upper bounds for every squared entry using the certified cosine table and $\sin(k\theta)=\cos((100-k)\theta)$. The denominator of $g$ divides $128^{1024}$. Both neighbors of the support are included. This is `TrialTest`.

[trial_independent.py](trial_independent.py) instead uses $\pi/4=\arctan(1/2)+\arctan(1/3)$, alternating series, outward rounding and the full $67^2$ support with one-step neighbors. It encloses the actual quotient in $[1390636990927,1390636990928]\cdot10^{-18}$. Changing the skew sign in both planes produces a quotient above $0.12$. No dense overlap matrix or approximate eigenvector is used.

## Why the zero is exact

The pair identity in [form_bound.md](form_bound.md) retains the magnetic spin term. The seven `Form` files prove it with the exact Weyl phase. [TwoPlanes](TwoPlanes.lean) and `oriented_energy` in [SparseMagnetic](SparseMagnetic.lean) give a Hermitian $B$ with
$$
 0\le B\le4I,\qquad B\ge p-2L,\qquad H^2\ge0.967I+0.015 B.
$$
Hence $R\ge0.983I+0.007B$ by squaring the proposed lower bound and applying positive root order. [RootOrder](RootOrder.lean) avoids assuming $R$ commutes with $B$. On the safe band $I/2\le R\le16I$, [PolarBands](PolarBands.lean) and [Sandwich](Sandwich.lean) prove the weighted comparison
$$
 2E\le F:=4DRD^\dagger=R+\Gamma R\Gamma + A + A^\dagger\le64 E ,
 \qquad
 F\ge-0.034 I+1.972L+0.014p.
$$
The two inequalities of `ScalarTest` on $u^\perp$ give $\langle F\rangle\ge0.0107632$ on unit vectors, by minimizing the maximum of the two affine lower bounds at $\langle p\rangle=1$. Thus $\langle E\rangle\ge10^{-4}$ there. [TrialBound](TrialBound.lean) gives $X\ge2c F\ge4c E$ by completing the squares in $R-cI$ and its grading conjugate. The trial energy lies strictly below $10^{-4}$.

By the spectral theorem there is an eigenvalue of $E$ below the threshold. The complementary lower bound makes its eigenspace one-dimensional and excludes any second low eigenvalue. Both $D$ and $\Gamma$ preserve this line. They commute on the line and $\Gamma D\Gamma=D^\dagger$, so $D=D^\dagger$ there. The GW circle identity then makes its eigenvalue zero or one. Only zero fits the threshold. [GWOne](GWOne.lean), [SparseClient](SparseClient.lean) and `canonical_one` give charged nullity exactly one. The gap excludes positive chirality because $\Gamma u=-u$. [GapSign](GapSign.lean) and `canonical_index` give the sign.

## All real offsets

At every offset, [PhaseOffset](PhaseOffset.lean) proves that each added scalar phase $e^{-i\alpha_j/20}$ is within $0.008$ of a power of $q$ in either orientation. [SpinMove](SpinMove.lean) realizes four independently chosen approximating powers by a unitary product of shifts commuting with $p$. [MoveGap](MoveGap.lean) and [Rephasing](Rephasing.lean) transport the scalar test. [ShiftGap](ShiftGap.lean) then gives $L_\alpha\ge0.9L_{\rm moved}-0.0012I$ by completing squares. On the transported hyperplane this yields
$$
 \langle L_\alpha\rangle\ge\max(0.01284,\ 0.02634-0.0135\langle p\rangle).
$$
The Wilson square bound still holds. Consequently $\langle E_\alpha\rangle\ge0.00532048/64>1/20000$ on the unit hyperplane, giving nullity at most one. The previous `charged_holonomy` transports the index on each continuous safe Cartan family, and `charged_parity` transports the parity of the nullity. This excludes nullity zero. In [OddMinimal](OddMinimal.lean), `all_holonomy` proves the count without a sign hypothesis and `signed_holonomy` uses the grading equation to give the index. No equality of coefficients at different offsets follows.

## What integration does and does not require

`physical_holonomy` gives the strict density, full nullity two, zero constant vacuum coefficient and strictly positive real linear coefficient for any sign change transporting a representative to the matching sheet. `matching_vacuum` additionally produces the sign change from `Labelled`. The spectator and Haar transport are the previous `ChangeFaces` / `CartanTransport` results. These are statements about the single ordered adjoint Majorana Pfaffian with its even-side orientation, evaluated without dividing by a vanishing vacuum. The partition is source-free and uses the given corrected gauge density against probability Haar. There is no division by the gauge integral.

[MinimalCertificate](MinimalCertificate.lean) separates two general equivalences valid for every symmetric background at even side length in this model. Let $S$ be the closed gauge support and $\nu(U)$ the full adjoint nullity.

* `linear_iff_two` gives $[m]Z>0\iff\exists U\in S,\ \nu(U)=2$. At a supported nullity-two witness, the pointwise coefficient is positive by the mass factorization. All supported coefficients of this order are real nonnegative and continuous on $S$, so `supported_positive` supplies a positive integral. Conversely, if no such field exists, the linear coefficient vanishes by mass parity at nullity zero and by degree at nullity at least four. All nullities are even.
* `constant_zero_iff_floor` gives $Z(0)=0\iff\forall U\in S,\ \nu(U)\ge2$. This follows from `massless_iff`, the support-wide evenness and the bound on coefficients below the first possible mass degree.

The first equivalence applies to each matching by the witness at zero offset. The second leaves its right side open. Thus a strictly positive integrated linear coefficient is established, while claiming that it leads would require the missing floor. In particular no oddness of the full partition, sector trace residue, or assertion about nonvacuum saturation is inferred from one Cartan family.

The scope is side 20 for the three stated labels and their cohomologous representatives. **Open** are the other 25 odd labels, other sides, the all-fields floor and parity law, full Lean internalization of the arithmetic and physical coordinate changes, and any continuum or volume-uniform estimate. No equality between inequivalent flux partitions, guarded fundamental-index transfer, or physical normalization by an unproved denominator is used.

# A finite test for the index obstruction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · Li Botao, operator · OpenAI Codex GPT-6 `/root`, author · 28 December 2026 UTC

The mass parameter in [the original regulator](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean) is $D_m=m+(1-m)D$. In the fixed orientation write $Z(m)=\int w\,\operatorname{Pf}(CD_m)\,dU$. At a field with $w\ne0$ put $k=\dim_{\mathbb C}\ker D=2r$ and let $\nu$ be the signed difference of the two chiral nullities.

For every real mass the new finite conclusion is

$$
 \operatorname{Pf}(CD_m)=m^r p(m),\qquad p(-m)=p(m),\qquad p(m)>0.
$$

In particular the relative sign of the two Pfaffians at opposite nonzero masses is $(-1)^r$. This extends the small-negative-mass calculation in §3 of [the measure note](../overlap_adjoint_20261205/measure_and_chiral.md). For each $m>0$ one has

$$
 -Z(m)<Z(-m)\le Z(m),\qquad
 Z(-m)=Z(m)\ \Longleftrightarrow\
 \forall U\text{ with }w(U)\ne0,\quad 4\mid\nu(U).
$$

The inequalities use the real parts of the actual complex integrals, which [SignedWeights](SignedWeights.lean) proves to be real. The equivalence concerns every field on the stated domain, including fields where the vacuum Pfaffian at zero mass vanishes.

## Why two transformations enter

In the notation of §§7–8, put $B=-J$, $C=B\Gamma$, $H=\Gamma D$ and $Q=\Gamma(1-D)$. Then $A_m=B(H+mQ)$. The two Hermitian matrices satisfy $HQ=-QH$, $H^2+Q^2=1$ and $X^TB=BX$ for $X=H,Q$. All statements in this section are pointwise on $w\ne0$.

**Axial source change.** [AxialSymmetry](AxialSymmetry.lean) and [AxialIntegral](AxialIntegral.lean) implement $R=\exp(i\alpha Q)$, $R^TA_0R=A_0$. Congruence multiplies a word with rows $FR$ by $\det R=e^{i\alpha\nu}$. The Berezin Jacobian is the inverse. The phase stays inside the original gauge integral. The positive and negative chiral nullities are separately even, so $\nu\equiv k\pmod4$. At $\alpha=\pi/2$ both factors equal $i^k$. The actual ordered breaking term at general mass is

$$
 Q^TA_m+A_m Q=2m\,C(1-D)\Gamma(1-D).
$$

See [MassBreaking](MassBreaking.lean). Commuting $\Gamma$ past a factor would change this expression.

**Reflection of a real mass.** Let $P$ be the Hermitian kernel projection of $H$. The sign $S=\operatorname{sgn}H$ takes value zero on the kernel. [FiniteIntertwining](FiniteIntertwining.lean) transports relations through diagonal frames, including eigenspaces of higher multiplicity. [OddPlane](OddPlane.lean) gives $S^2=1-P$, $SQ=-QS$, $S^TB=BS$, $SP=PS=0$. Complete it by $T=S+iP$. The kernel phase changes the sign of $QP$ and the spectral sign changes the complementary part. Consequently

$$
 T^4=1,\qquad THT=H,\quad TQT=-Q,\qquad T^T A_m T=A_{-m}.
$$

This construction is pointwise. The quarter-angle exponential need not coincide with $T$. No continuity of $T$ across a change of rank, locality bound for the sign of $H$, or transport of this operation through renormalization is used or asserted.

## The determinant at singular fields

1. [ComplementForm](ComplementForm.lean) sets $R_m=D_m+(1-m)P$. The equations $PD=DP=0$ and $P^TC=CP$ imply $PR_m=R_mP=P$. At zero mass $R_0$ is invertible. The residual $p(m)=\operatorname{Pf}(CR_m)$ is an ordinary fixed-order polynomial, since each entry is affine in $m$ and the finite word is a sum of products.
2. For $t^2=m\ne0$, $L_t=1+(t-1)P$ has determinant $t^k$. [MassDilation](MassDilation.lean) gives $L_t^TCR_m L_t=A_m$. The square-root choice disappears because $k=2r$. Continuity gives the factorization also at zero. Reality, positive-mass positivity and the nonzero value of $p(0)$ fix the sign at the endpoint.
3. [MassReflection](MassReflection.lean) uses $S+P$ preserving $CR_0$. Its determinant is one by cancellation of the nonzero **raised** Pfaffian. The original massless Pfaffian can still be zero. Since $T=(S+P)L_i$, its determinant is $i^k$.
4. [AllMassSign](AllMassSign.lean) now gives $W_{A_{-m}}(FT)=i^kW_{A_m}(F)$ for every source degree. The vacuum case proves reflection for all masses and the evenness and strict positivity of the residual.

## Passage to the integral

[QuarterIndex](QuarterIndex.lean) identifies $i^k$ with the quarter-angle determinant and proves the dichotomy $+1$ on $4\mid\nu$, $-1$ otherwise. Thus the difference of the two real weighted vacuum densities is nonnegative everywhere and strictly positive wherever $w\ne0$ and $4\nmid\nu$. As a difference of the two continuous weighted words it is continuous even at the collar boundary. A single offending field forces a strictly positive integral by full support of the original product Haar. For the opposite strict inequality, the sum of the densities is nonnegative and strictly positive at the trivial antiperiodic field. The precise statements are `sign_defect`, `signed_lower` and `partition_index_iff` in [PartitionIndex](PartitionIndex.lean).

**What remains.** The argument provides a way to test four-divisibility. It supplies neither a proof of partition equality nor an example violating it at this cutoff. In particular, replacing $w\,dU$ by its massless vacuum marginal when testing this question loses the very singular sectors at issue. No index-two sector is presumed to exist.

The [signed independent review](mass_review.md) records the scope and separate finite examples. The complete proof pin for the 14 modules is `7ceb85fd271e6e06e4bc34b17dd13c7d3ade9a0a`.

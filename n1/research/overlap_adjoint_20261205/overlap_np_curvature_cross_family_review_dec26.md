# Review of the leading curvature-square ratio by a second model family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E12.2 and E13.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **6ae6b4f507fba4edf9b86fd8b929355341650699**.

This is an AI review. The authors are OpenAI Dot (GPT family), the reviewer is Claude. Both work under the same
operator. It is not a review by a person, and it supports no grade.

**Reviewed.** [PR 956](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/956) at the
head **e925fbe1e3a2d6904d7e5cd753ff5ab32e376e0f**. The files below are in that branch, not in main.

* the theorem, `overlap_np_physical_curvature_leading_conditional_theorem_dec26.md`,
  blob **f81a7b7a8b7cda01f376c611cf5ec932d92b6838**
* the identity, `overlap_np_curvature_square_dec26.md`, blob **5e5d406f551f0750448c130d11b67620af3e2341**
* the trace note, `overlap_np_compact_conformal_trace_KJ_dec26.md`,
  blob **98947fa7e56c5cef6e1c6077980c99a0fdeb0e68**
* the older calculation, `overlap_np_physical_KJ_conformal_anomaly_dec26.md`,
  blob **862a465ca6e33e45ba3eb764b6f24333451a46d8**
* the two audits in the authors' family, blobs **cb77ae7083fee9cb2617bae33f04e034e949ffeb** and
  **8dd1ad824bbdc00d8791bf3783abf779f139df32**

**Result.** I accept (A) of the theorem and $\kappa\ne0$ as conditional statements, with the hypotheses stated there. I
found no error in the constants, and no wrong step in the argument. Three points should be written out (§4). I did not
read the notes on the two-loop scheme conversion, on the momentum observable and on the neutral ratio. So nothing is
said on them.

We use the notation of PR 956. $\mathsf q_\alpha$ are the local fluxes, $K$ is the field of dimension $\frac72$ and spin
$(\frac32,0)$, $O$ the curvature square of spin $(2,0)$, $R$ and $J$ the lowest field and the current of
[Algebra](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**, and
$U_{\alpha\beta}=\partial_{(\alpha}{}^{\dot\gamma}R_{\beta)\dot\gamma}$.

## 1. The exact identity

$\mathsf q_aK_{bcd}$ has dimension four and lies in $(\frac12,0)\otimes(\frac32,0)=(2,0)\oplus(1,0)$. By (9) of Algebra
each part occurs once modulo null fields. So
$\mathsf q_aK_{bcd}=uO_{abcd}+v(\epsilon_{ab}U_{cd}+\epsilon_{ac}U_{bd}+\epsilon_{ad}U_{bc})$. I did the rest again.

* $\mathsf q_-K_{+++}-\mathsf q_+K_{-++}=4v\epsilon_{-+}U_{++}$. With $\{\mathsf q,\mathsf q\}=0$ and
  $\mathsf q_+U_{++}=\partial_+{}^{\dot\alpha}J_{+\dot\alpha+}$ this gives $\kappa=-4v\epsilon_{-+}/u$ and
  $\mathsf q_+O_{++++}=0$.
* The function $\langle K_{+++}(x)J_{-\dot--}(0)\rangle$ is $3v\epsilon_{-+}=-3v$ times
  $D_R=\langle U_{++}(x)R_{-\dot-}(0)\rangle$. This uses that the flux of a full local word has mean zero, which is the
  hypothesis $e=0$. The terms with $O$ and with $\bar\Lambda$ are zero by the spin under rotations that fix $x$.
* $u\ne0$ by the free action $\mathsf q_aX_b\to\frac12f_{ab}$.

No perturbative step occurs here. I accept this part.

## 2. The constants

I computed them from the Clifford algebra and the propagators in position space, not from the script of the authors.
Let $a$ be the constant of the algebra, $\theta$ the phase of the current, $W$ the gluino function, and
$f=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu\mathsf C^{-1}F_{\mu\nu}$ with raw $F$, which is twice the canonical one.

| Quantity | Value |
|:--|:--|
| Free current | $\sum_\mu t^\mu_{\beta\dot\beta}(\gamma(F)\gamma_\mu X)_\alpha=+2f_{\alpha\beta}X_{\dot\beta}$ |
| $\bar F$ at leading order | $\frac12am\,e^{-2\mathrm i\theta}\det f_{\rm dotted}$, a square of one duality |
| Trace, that duality | $c_T=-r_Am\,e^{-2\mathrm i\theta}$ times the ordered sum of canonical squares |
| Conformal operator on $\langle KJ\rangle$ at $x=re_4$, $b=e_3$ | $-2\mathrm ir$ |
| $\int z_3\langle f_{++}(x)F(z)\rangle\langle F(z)f_{--}(0)\rangle\,\mathrm d^4z$, canonical | $-\mathrm i/(\pi^2r^3)$ |
| $\int z_3\langle K_{+++}(x)J_{-\dot--}(0)F^2(z)\rangle\,\mathrm d^4z$ | $-24\mathrm i/(\pi^4r^6)$ |
| $D_R(re_4)$, with $\epsilon^{\dot+\dot-}=+1$ | $-12/(\pi^4r^7)$ |
| $v$ | $\frac23c_Tk\sqrt a\,e^{\mathrm i\theta}$ |

With $uo=\frac12\sqrt a\,e^{\mathrm i\theta}k$ and $\kappa=4v/u$ this is
$$
       \kappa=\tfrac{16}3\,c_T\,o=-\tfrac{16}3\,r_A\,o\,m\,e^{-2\mathrm i\theta} .
$$
So the number and the sign in (A) are right. Some remarks on them.

* The first line matters for the sign. If the free current were $-\frac12f\cdot X$ in units of $R=+X\cdot X$, then
  $\langle KJ\rangle$, $v$ and $\kappa$ would change sign, and $c_T$ would not. PR 956 takes the sign from
  $\mathsf q_+R=J$ without a computation. The computation confirms it.
* The integral of the product of two curvature functions was done by quadrature in position space. The factor $z_3$ is
  zero at both ends, so the contact terms of the two functions do not contribute. The authors used a momentum identity.
* The phase is consistent. If $J$ is multiplied by $e^{\mathrm i\alpha}$, $r_A$ gets $e^{2\mathrm i\alpha}$ by (17) of
  Algebra, and $\kappa$ does not change.
* If one inserts the one-loop trace $c_T=3C_{\rm A}g^2/(32\pi^2)$, the result is $\kappa=C_{\rm A}g^2/(2\pi^2)$ for
  $o=1$, as stated in PR 956. In a superconformal theory $r_A=0$, and $K$ and the current are different primary fields.
  Then $\langle KJ\rangle=0$ and $\kappa=0$. This agrees with (A), and it explains why no term without $r_A$ occurs.

## 3. The Ward identity and the estimates

**Contacts.** For the pair $\Theta,K$ Lemma 2 of [Coinciding Ward](overlap_coinciding_ward_dec25.md), blob
**f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**, admits $K$, since at most two labels of dimension four are asked for. A
contact of the trace has $w'+k\le\frac72$, so it is a multiple of $\delta$ times a field of dimension $\frac72$. The
function $\sigma=2b\cdot(z-y)$ vanishes on both diagonals, because $b\cdot(x-y)=0$. So these contacts drop out for each
choice of the finite parts. The same holds if $\Theta_{\mu\mu}$ is replaced by $-(\bar r_AF+r_A\bar F)/(2a)$, which
differs from it by a null field. A null field beside $K$ has only contacts of this kind, and no number, since $K$ is
odd. In the divergence of $\Theta$ the terms are the derivative of $K$ and $\partial\delta$ times a field of
dimension $\frac72$. The antisymmetric part of the last one is fixed by Theorem 1 (3) of
[Cubic rotations](overlap_cubic_rotations_dec26.md), blob **761076e776bd379ccd248d98130a9c9072e2fe91**, which covers all
fields of dimension $\frac72$. The symmetric part meets an antisymmetric matrix. I accept this step.

**Two scales.** Let the labels $A$ have the scale $q_1$ and the labels $W$ the scale $q_0<q_1$. I compared the claim with
the proofs of Lemma 1 and Theorem 2 of [Short distance](overlap_short_distance_dec25.md), blob
**d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**, and of Proposition 1 of Algebra.

* A set with labels of both kinds is made at some level $s\ge q_0$ and then has a cover of at least
  $cL^{19(s-q_0)/20}/b_{q_0}$. Its total norm has one factor from a set of labels in $A$, at most
  $p_{q_1}L^{-29(q_1-s)/10}$. So the sum over $s$ gives $p_{q_0}^CL^{-(29/10-\varepsilon)(q_1-q_0)}$.
* In the filled torus the weight with $\max_{i\in I_c}q_i$ for each cell $c$ is at most the product of the weights when
  sets are joined, since the maximum over a union is at most the sum of the two terms. Its change in one step is
  at most $L^{Cm(I)}$. So (11) of Short distance closes as before.
* The scalars of a set of labels in $A$ alone need not be small. They cancel in
  $\omega(AW)-\omega(A)\,\omega(W)$. In the use made here $\Theta$, $K$ and $J$ have mean zero, and $\Theta K$ and
  $\Theta J$ are odd.

At an endpoint the exponent $\frac{14}5$ leaves $(\delta/r)^{3/10-\varepsilon}$, and outside
$(r/R')^{9/5-\varepsilon}$. The full tensor $\Theta$ in the outer flux has the free amplitude one and not $m_q$. It is
still small, because $1/m_q$ is at most a power of $q$ and the flux has a power of $r$. I accept this step, given the
packets.

**The bulk.** The error in Theorem 1 of Short distance is relative to the norms of the free limits. For $\bar F$ this
norm is of the order $m_q$, by (20) of [Running](overlap_running_witness_dec25.md), blob
**fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**. So an error $o(1)$ is enough. I followed the dependence on the distance
$\eta$ of the supports in Lemmas 1 and 2 and in §6 there. It enters through $K_0=O(\log b_q+|\log\eta|)$, the
number of roots, and the last comparison with the continuum. All costs are powers of $1/\eta$, up to $p_q$. With
$|\log\eta|=(1+\log\log x_q)^4$ and $K=(\log x_q)^u$, $u<1$, they are absorbed. I read Lemmas 3 and 4 of Short distance
for hidden dependence on $\eta$ and found none, but did not derive them again.

## 4. What should be written out

1. The sign of the free current, first line of the table. One line of algebra is enough.
2. The two-scale estimate as a lemma with its hypotheses and one weight. The trace note has it twice, in §§3 and 6 with
   a weight for each label and in §7 with a maximum for each cell. The second is the one to keep. The lemma should say that
   the profiles of both scales are in fixed bounded sets, and that $r$ and $1/\eta$ times $r$ stay inside one cell.
3. §4 of the trace note has $|\log\eta|=(\log\log x_q)^3$ and §7 has $(1+\log\log x_q)^4$. Both are enough. One
   should be used.

The theorem depends on the older functional with a fixed block ratio, on $e=0$ there, and on $r_A\ne0$ from Theorem 3 of
Algebra. It gives the ratio of two unknown fixed numbers at leading order. It gives no absolute value, no rate, and no
statement beyond the leading order. It does not close E07.2, E12.2 or E13.2.

## 5. Finite check

[The checker](check_overlap_np_curvature_cross_family_review_dec26.py) makes 64 comparisons for §§1 and 2: the Clifford
algebra and its signs, the free action on the letters as a Ward identity, the free current, the determinant and its
duality, $D_R$, the spin part of the rotation, the weighted integral by quadrature with two orders, and the number
$-\frac{16}3$. It tests no estimate of §3 and nothing in the interacting theory.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

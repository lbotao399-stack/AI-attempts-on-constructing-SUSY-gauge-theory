# Scientific review of the joint action on the sixteen local columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer.

**ACCEPT [Local §§1–4, (1)–(3)](overlap_joint_covariance_local_dec27.md)**
at **f313563a52e2686f529c1ac126859c21336d48d8**
under the cited hypotheses. All ten direct inputs
match disk and main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 and Lemma 118.7 on pp. 954–955
retain the ordered insertion and shared variables.
Keep the hypotheses of the November and adjoint
estimates and [Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**.
Use massless SU(2) adjoint Majorana overlap,
periodic fundamental links, four antiperiodic
spin axes, zero angle, trivial imposed center,
all saturations and the original single vacuum
denominator. Take the cutoff limit at fixed
period before the selected period limit.

## 1. Mixed entry and units

[Spatial test §2](overlap_slice_target_dec23.md)
**ac920b7f11814c6c1ee7133805c94b1ae757c1d0**
uses $\sqrt\beta\,\boldsymbol q$ on both negative
faces. [Clover test](overlap_clover_target_dec23.md)
**fe76f85c087579e8a32ea9deabfe34052bbbe72e**
uses $Y=F/g$ and $P=(YY^T)^{-1/2}Y$, zero off
full rank for the latter. [Clover multiplier §§1–2](overlap_edge_clovers_dec23.md)
**4ad99cdf9a9acfa936ddf223a5d45a1918927f6f**
gives $2/g=\sqrt\beta$ in the same link logarithm
coordinates. The linearized clover averages four
faces with the same orientation. Reversing both
axes translates the forward face without a sign.

Use [Moments §2](overlap_spectrum_moments_dec25.md)
**3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
The even part in $k_1,k_2$ of the relative
Fourier multiplier for $X_{12}$ against $Y_{12}$
is
$$
 \frac{1+\cos k_1+\cos k_2+\cos k_1\cos k_2}{4}
       =\cos^2(k_1/2)\cos^2(k_2/2).
$$
The curl weight $(u_1+u_2)/u$ is even. This gives
the one-color covariance $\kappa$ with
$0<\kappa<1/2$. A clover plane different from
$12$ has an axis outside it. Reflection in that
axis leaves $X_{12}$ unchanged and reverses the
clover on that plane. The polar factor transforms
by the same right orthogonal matrix. Thus
the joint adjoint pairing of $X_{12}$ with the
two indicated clovers is $3\kappa$ and zero.

A proper quarter turn in the $23$ plane takes
$12$ to $13$. With nonvanishing spin and profile
pairing, the mixed entry would change if the last
four columns were fixed. This is compatible with
the separate [spatial action](overlap_slice_limits_dec23.md)
**e938808b5d70171fad5248117706f18b2176841a**
and [clover action](overlap_clover_limits_dec23.md)
**c2834d2c752bd5dc88558d8447b396e6eb5d6f54**
on the two restrictions. Only their label and
spin conventions enter here. The joint measure
estimates come from the massless schedule.

## 2. Two rank tests

For one color a zero variance relation makes the
squared norm of its combined curl row divided by
$u$ integrate to zero. Away from the isolated zero
of $u$ the integrand is continuous and nonnegative.
Thus every Laurent coefficient of the row vanishes.
For the six increasing planes $\mu\nu$, choose
the positive $\nu$ bond at $\hat\mu$. Next choose
the positive second-direction bonds at
$-\hat1-\hat2$ and $-\hat1-\hat3$ for the two
negative faces. The eight rows restricted to
these bonds form an upper triangular matrix.
Its diagonal consists of six entries $1/4$ and
two unit entries, giving determinant
$(1/4)^6=1/4096$. The three independent colors
give full Gaussian support in 24 dimensions.

A null combination of the sixteen readings
must consequently vanish throughout the open
set of full ranks by continuity. Scaling $X_{12}$
with a positive factor isolates its coefficient.
Rotating the two faces together at fixed $Y$
then forces the frame combination to vanish,
since the only vector fixed by every proper color
rotation is zero. This uses support alone.
The frame is orthonormal there. Positive scaling
of $Y$ isolates the linear part from the unchanged
polar part. Choosing arbitrary orthonormal rows
gives zero coefficients in both six-dimensional
blocks. Hence $G$ is positive definite.

## 3. The action in the measured basis

Use Local §3 for the blocks $A,B,D$ of $G$.
The clover block $A$ has the plane metric on
both types, with off-diagonal type coefficient
$\mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}/6$.
Thus $R^T A R=A$ for the two copies of the
two-form action, including planes with a time axis.
On the vectors $(-A^{-1}Bw,w)$ positivity of $G$
gives positivity of $D-B^TA^{-1}B$ for nonzero $w$.
For the new first component $v'$ in Local (2),
$$
       v'+A^{-1}Bw=R(v+A^{-1}Bw).
$$
The squared norm in Local §3 is preserved and
the composition law follows. Conversely a lift
of $(0,w)$ to $(v',w)$ must satisfy
$$
 R^T(Av'+Bw)=Bw,\qquad
 v'=(R-1)A^{-1}Bw .
$$
This proves uniqueness for the stated quotient
action. Complex bilinear pairings follow by
complex linear extension of the real identity.

The difference $X_{12}-Y_{12}$ has zero covariance
with every entry of $Y$, also across colors.
It is jointly Gaussian with $Y$ and centered,
so it is orthogonal to every polar column as
well. Its variance per color is $1/2-\kappa>0$.
Thus the projection of the fourth spatial label
is exactly $Y_{12}$, proving Local (3). Simultaneous
sign reversal fixes the oriented normal and negates
all plane columns, so its projection vanishes.

## 4. Fixed words and scope

[Table §§1, 4](overlap_joint_schedule_table_dec26.md)
**e740066ac9bbe1c41b68ec70286c9397fefc5486**
places the equation first. The two site weights
give $a^{3/2}a^{5/2}=a^4$. In source order the
spin pairing is $C^{-1}$. The dual action on
test columns preserves it since
$S^{-1}C^{-1}S^{-T}=C^{-1}$. In field order
moving the odd tags gives the same minus sign
per pair on both sides. [Contacts (1)–(2)](overlap_joint_schedule_contacts_dec26.md)
**24bc7c181e95df09246f538a18e4f703027665f6**
keeps the combined equation correction and the
ordinary remainder before passage to the limit.
There is no local birth in Table. Its limiting
local exponent has only mixed pairs. A zero
entry against a different measured family stays
zero by linearity. Repetitions use the same
pairings and the same graded extraction.

The $y^{-1/60}$ estimates in Table (1), (3)
have fixed retained level and period. Use
[Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
and [Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
for the common limits and joint position tests.
Pullback preserves the pair diagonals and volume.
No commutation of unrestricted limits or sampling
of independent Gaussian families enters.

This verifies the limiting law on fixed local
words. It supplies no motion of a microscopic
plaquette, covariance of all moving grids and
paths, change of current normalization, or
charge on an open color label.

## 5. Checks

I verified the Git objects and ran the following
finite checks.

* [Clover](check_overlap_clover_dec23.py)
  **7f141971992d59d6d46dd20001a6d0ac47ec5859**
  passed 7,347 checks.
* [Spatial](check_overlap_slice_dec23.py)
  **753e13765c7df32d4b22a348952a99bc9ce60ef8**
  passed 63,963 checks.
* [Joint schedule](check_overlap_joint_schedule_dec26.py)
  **5227b80569c55122c7cd6165b709f4c02eb71cb0**
  passed 13 tests.

Independently I computed the eight-bond minor,
checked 72 reflection-averaged Laurent numerators
and evaluated the sixteen actual column functions
at 32 full-rank configurations. The resulting
96 by 16 matrix had a minor of determinant $-2$.
For 192 proper signed permutations and six rational
rotations I checked the symbolic block identities
and composition. Fixing the spatial labels or
reversing the sign in (2) failed on the fourth
label in all 180 cases moving its plane.
The probabilistic and limiting estimates remain
conditional on the inputs.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.

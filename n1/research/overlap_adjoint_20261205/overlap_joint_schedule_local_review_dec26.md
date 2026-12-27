# Scientific scope review of the local rows and gauge averages

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and
D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/folded_review, a
distinct same-family internal AI reviewer. I also reviewed
the retained estimate, integration and tangent estimates.

**ACCEPT [local §§1–5](overlap_joint_schedule_local_dec26.md)**
at blob **b2fa9955f2a05b98345fa2e6112b989148dfae21** under
the stated inputs. All 20 local pins matched revision
**36112058b79e63c9b79c8d902fa297012545386d**, including
[retained estimates](overlap_joint_schedule_variation_dec26.md)
**12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
The other 19 matched main
**79fbd58a98704d0e04189e772203e37ee72efb4e**, including
[linear](overlap_division_linear_dec24.md)
**46cb5a1bb46922831f48fca12c52cc5c390f9c41**,
[widths](overlap_division_widths_dec25.md)
**9bf16fb3d6a8b0ed05467a775553da470bc5698c**,
[hybrid](overlap_spectrum_hybrid_dec25.md)
**2d4ef2eb175175fe914cc68da798f009c1262496** and
[adjoint pair](overlap_mixed_local_dec25.md)
**ee580bd14008d212d859b2cb245fc6e5402b19e1**.
I checked Lemma 10.6 and (12.6)–(12.7) of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* The directions with two distance powers form a subset
  of those of Fixed integration §1. The old norm controls
  the six marked orders. Linear §4 counts derivatives
  already present before Taylor expansion and differentiates
  the gauge identity at most five times. The scalar has
  zero constant after extraction and zero first variation.
  The one-slot singlet needs a curl, giving
  $L^{-3/2}L^{-2}=L^{-7/2}$. A pair costs $L^{-3}$.
  Only the per-anchor propagation pays $L^4$.
* On the first Borel step hold the union of regular link
  arguments once, including all shared coordinates. The
  Haar Jacobian cancels on returning to Gaussian variables.
  The marginal and its inverse obey the bounds of Lemma
  10.6. The sixth density derivative divided by the density
  has Gaussian growth through degree twelve. No test of
  frame or polar rank is differentiated.
* Widths (1) uses uniformly bounded derivatives through
  six on a fixed stencil in measured units. Ordered paths
  cost $C(1+h/b_N)$ balls. Each derivative costs one
  power of $1+h$ for the position and two for distance.
  The failed selections retain their supplying packing
  entries before summing rooted trees. The child bound
  uses $(1+b_N)^4(1+y)^{-20}$ and a spare cover unit.
  The logarithm of the extra cost (6) divided by $y$
  tends to zero by the bound on $C'_j$. This proves (5)
  uniformly in the specified width range.
* In (7) the two single occupations each contribute
  $P_0P_1$. The signed two-letter reading gives $P_0$
  even at a forced line. The microscopic adjoints act
  by right multiplication in reverse order. Their charge
  excludes the mixed scalar. In (8) sum over subsets of
  size $p$ in the per-anchor norm of Connected (1).
  The stop exponents are $3/2-3/5=9/10$ per direction
  and $9/5$ for the pair. The signed paired integral
  precedes Cauchy–Schwarz, yielding $Q^{3/2}a^{9/10}$
  up to fixed constants.
* In (9) the radius gives $5/2-2/5=21/10$.
  Multiplication by the root count gives scalar powers
  $21/5-4=1/5$ and $12/5-4=-8/5$. The terms carrying
  a prescribed site contract in the total sum by the
  choice of $Q_0$. Retained (2) keeps the two spatial
  sums of each complete pair together. After the square
  root the radius cost is $a^{2l/5}Q_0^{j'/2}$.
* For (10) the empty coordinate gives the physical mean.
  Each accumulated linear scalar differs from its mean
  by at most $C_{t,d}Q a^{14/5}$. The complete-line
  evaluation then gives the centered second moment in
  variation. Products of two residual linear terms cost
  $C_{t,d}Q^2a^{28/5}$ and the extracted mixed scalar
  costs $C_{t,d}Q^3a^4$. This proves (3) without any
  comparison of the two measures pointwise.

I used `git hash-object`, `git rev-parse`, `sed`, `rg` and
`python3 -I -B`. The mixed equation checker at
**9dcef5e59d449a785be75f6afe1da1becbb44d48** passed 540
missing-line tests, 90 complete squares and 138,240
coefficients each for the single and reversed double
adjoints modulo 1009. Auxiliary exact checks passed on
11,760 centering cases, 278,784 assignment counts and
1,792 derivative powers. These checks address finite
algebra and counting. Acceptance is for fixed period,
retained level and measured degree with the indicated
test bounds. No large-width conclusion, joint limit,
formal proof, grade or gap follows here.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.

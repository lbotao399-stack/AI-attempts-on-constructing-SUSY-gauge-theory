# The complete weighted inverse, its shift, and the physical Receipt

**Pure October Yang–Mills; a bounded source derivation, not a Lean replay.**

Task: `october-pure-reproduction`, [Issue #112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112).
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/ym_proof_understanding`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

Primary source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/YM/`.
The accompanying registry compares the selected files with
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit supplies the weighted inverse previously imported by the
[physical stationary branch](physical_stationary_branch_derivation.md)
and the [analytic Taylor producer](physical_taylor_analytic_producer_derivation.md).
It reconstructs the finite-torus sum, the exponential perturbation,
the exact loss of coercivity, and the full nonnegative-shift estimate.
The original complete operators and all derivative legs are retained.
The source's finite-dimensional conversion from a whole inverse estimate
to its native kernel reads is identified explicitly below; its coordinate
implementation is not a new field construction in this derivation.

## 1. The all-period counting input

The source fixes an arbitrary `n : Side`, a finite index type `ι`,
a site map `l : ι → Site n` and a natural number `K`.
`Multiplicity l K` means
\[
\forall x:\operatorname{Site}n,\qquad
\#\{i:\iota\mid l(i)=x\}\le K.
\]
The source's `separation` is the torus max-distance, with its symmetry
and triangle inequality. Its exponential kernel and its counting price
are
\[
\begin{aligned}
\operatorname{Decay}\alpha\,i\,j
 &=\exp\!\bigl(-\alpha\,\operatorname{separation}i\,j\bigr),\\
\operatorname{countCost}\alpha
 &=\frac{\exp(2\alpha)\,6!}{\alpha^6}\,2^4
  =\frac{11520\,\exp(2\alpha)}{\alpha^6}.
\end{aligned}
\]
The hypothesis throughout the summation argument is \(\alpha>0\).
Neither formula contains the period.

### 1.1 The exact finite shell estimate

In `decay_count` the original local definitions are
\[
\begin{aligned}
d(i)&=\operatorname{separation}x\,i,\\
s(k)&=\{i:\operatorname{Site}n\mid d(i)=k\}.
\end{aligned}
\]
Every member of \(s(k)\) belongs to \(\operatorname{halo}k\,\{x\}\).
`Corona.box_size` counts the integer-cover box exactly:
\[
\#\operatorname{box}k=(2k+1)^4.
\]
`Corona.halo_size` uses the image of
\[
\{x\}\times\operatorname{box}k
\longrightarrow\operatorname{Site}n,\qquad
(x,v)\longmapsto x+\operatorname{wrap}n\,v.
\]
The required statement is image-cardinality at most domain-cardinality;
no injectivity of this map on a small torus is asserted. Consequently
\[
\#s(k)\le(2k+1)^4.
\]
The cover/torus distance and lift identities in this inclusion are the
retained elementary lattice geometry input.

Write \(a=(k:\mathbb R)\), as in the source. Since
\(\alpha(a+2)>0\), the sixth exponential-series term gives
\[
\frac{(\alpha(a+2))^6}{6!}
\le \exp(\alpha(a+2)).
\]
Taking reciprocals and using
\(-\alpha a=2\alpha-\alpha(a+2)\) gives
\[
\exp(-\alpha a)
\le
\exp(2\alpha)\,
\frac{6!}{(\alpha(a+2))^6}.
\]
The entire shell therefore satisfies
\[
\begin{aligned}
\sum_{i\in s(k)}\operatorname{Decay}\alpha\,x\,i
&=\#s(k)\,\exp(-\alpha a)\\
&\le (2a+1)^4
 \exp(2\alpha)\frac{6!}{(\alpha(a+2))^6}\\
&\le (2(a+2))^4
 \exp(2\alpha)\frac{6!}{(\alpha(a+2))^6}\\
&=\operatorname{countCost}\alpha\,\frac1{(a+2)^2}\\
&\le\operatorname{countCost}\alpha\,
 \frac1{(a+1)(a+2)}.
\end{aligned}
\]
The exact shell weight telescopes:
\[
\frac1{(k+1)(k+2)}
=\frac1{k+1}-\frac1{k+2},
\qquad
\sum_{k=0}^{N-1}\frac1{(k+1)(k+2)}
=1-\frac1{N+1}.
\]
The source takes the finite integer
\[
M=\sup_{i:\operatorname{Site}n}d(i)+1.
\]
Every site occurs in exactly one \(s(k)\) with \(0\le k<M\). Thus
\[
\begin{aligned}
\sum_{i:\operatorname{Site}n}\operatorname{Decay}\alpha\,x\,i
&\le
\operatorname{countCost}\alpha
\left(1-\frac1{M+1}\right)\\
&\le \operatorname{countCost}\alpha.
\end{aligned}
\]
This is a finite sum argument on every period, including a one-site
period. The terminal bound has removed \(M\) completely.

### 1.2 Every native label is counted

`Multiplicity.count` sums over the complete fibers of the site map:
\[
\begin{aligned}
\sum_{i:\iota}\operatorname{Decay}\alpha\,x\,(l(i))
&=
\sum_{y:\operatorname{Site}n}
\#\{i:\iota\mid l(i)=y\}\,
\operatorname{Decay}\alpha\,x\,y\\
&\le
K\sum_{y:\operatorname{Site}n}\operatorname{Decay}\alpha\,x\,y\\
&\le K\,\operatorname{countCost}\alpha.
\end{aligned}
\]
All labels at a site remain in the sum. A physical color or direction
factor enters through the actual supplied multiplicity \(K\).
The theorem does not replace that multiplicity by \(1\).

Source: `Push/STATIONARY_UNIFORM/Count.lean`,
`Decay`, `countCost`, `harmonic`, `decay_count`,
`Multiplicity` and `Multiplicity.count`;
`Corona/Fill.lean`, `box_size` and `halo_size`.

## 2. Coercivity and the two complete-space norms

For \(S:\operatorname{Matrix}\iota\,\iota\,\mathbb R\),
`Charge S M` is the complete counting quadratic inequality
\[
\forall v:\operatorname{Positions}\iota,\qquad
M\,\operatorname{dotProduct}(v,v)
\le \operatorname{dotProduct}(v,S*_{\!v}v).
\]
Here `dotProduct` is the source's counting inner product; it is the
entire field pairing. The notation `*ᵥ`, written \( *_{\!v} \) in the
displays, denotes its original full matrix action.
`Sealed l a S C` is the simultaneous all-kernel-read contract
\[
\forall i,j:\iota,\qquad
|S(i,j)|
\le C\exp\!\bigl(-a\,\operatorname{separation}(l(i),l(j))\bigr).
\]

For \(a>0\), \(C\ge0\), and `Multiplicity l K`, the full row sum obeys
\[
\sum_j|S(i,j)|
\le C K\,\operatorname{countCost}a.
\]
Distance symmetry gives the identical full column sum. More generally,
for every real \(r<a\), including negative \(r\),
\[
\begin{aligned}
\sum_j |S(i,j)|
 \exp\!\bigl(r\,\operatorname{separation}(l(i),l(j))\bigr)
&\le
C\sum_j\exp\!\bigl(-(a-r)\operatorname{separation}(l(i),l(j))\bigr)\\
&\le C K\,\operatorname{countCost}(a-r).
\end{aligned}
\]
The source uses only \(a-r>0\) in this last statement.

`rows_test` turns a full absolute row sum at most \(C\), with
\(C\ge0\), into the original sup-norm bound
\[
\forall v,\qquad \|S*_{\!v}v\|\le C\|v\|.
\]
`quadratic_test` uses both full row and column sums at most \(C\) and
gives
\[
\left|\operatorname{dotProduct}(v,S*_{\!v}v)\right|
\le C\,\operatorname{dotProduct}(v,v).
\]
These two native finite-dimensional norm identities are retained in
their full-space forms. Their component implementations are not needed
to change the physical field.

Consequently `Charge.transfer` has the exact implication
\[
\begin{gathered}
\operatorname{Charge}S\,M,\quad
\operatorname{Sealed}l\,a\,(S-T)\,C,\quad
a>0,\quad C\ge0,\quad\operatorname{Multiplicity}l\,K\\
\Longrightarrow\quad
\operatorname{Charge}T\,
\bigl(M-C K\,\operatorname{countCost}a\bigr).
\end{gathered}
\]
For every complete \(v\), its calculation is
\[
\begin{aligned}
\operatorname{dotProduct}(v,T*_{\!v}v)
&=
\operatorname{dotProduct}(v,S*_{\!v}v)
-\operatorname{dotProduct}(v,(S-T)*_{\!v}v)\\
&\ge
M\,\operatorname{dotProduct}(v,v)
-C K\,\operatorname{countCost}a\,
  \operatorname{dotProduct}(v,v).
\end{aligned}
\]
No self-adjointness of \(T\) is required here.

### 2.1 The counting inverse estimate

If \(M>0\), `Charge S M` holds, and \(S\) has a two-sided inverse,
the original `Charge.energy_inverse` gives
\[
\operatorname{dotProduct}(S^{-1}*_{\!v}v,S^{-1}*_{\!v}v)
\le M^{-2}\operatorname{dotProduct}(v,v).
\]
To reproduce the complete-vector argument, retain the source's
\(w=S^{-1}*_{\!v}v\). Then
\[
S*_{\!v}w=v,\qquad
M\,\operatorname{dotProduct}(w,w)
\le\operatorname{dotProduct}(w,v),
\]
and Cauchy–Schwarz gives
\[
M^2\operatorname{dotProduct}(w,w)^2
\le\operatorname{dotProduct}(w,v)^2
\le\operatorname{dotProduct}(w,w)\operatorname{dotProduct}(v,v).
\]
If \(\operatorname{dotProduct}(w,w)=0\), the conclusion is immediate.
Otherwise division by that positive number and by \(M^2\) proves the
displayed inverse bound. This calculation has no dimension factor.

The sup norm and the counting inner product are used at their actual
source locations. No period-dependent equivalence between them is
inserted.

Source: `Push/STATIONARY_UNIFORM/Resolvent.lean`,
`Charge`, `Sealed`, `Sealed.row`, `Sealed.weighted`,
`rows_test`, `quadratic_test`, `Charge.transfer` and
`Charge.energy_inverse`.

## 3. The exact exponential perturbation

The original full matrix is
\[
\begin{aligned}
\operatorname{tilt}r\,l\,x\,S(i,j)
={}&
\exp\!\left(
r\bigl(
\operatorname{separation}x\,(l(i))
-\operatorname{separation}x\,(l(j))
\bigr)\right)S(i,j).
\end{aligned}
\]
The center \(x:\operatorname{Site}n\) is arbitrary.
The source hypotheses of `Sealed.tilt` are precisely
\[
\operatorname{Sealed}l\,a\,S\,C,\qquad
a>0,\qquad r>0,\qquad C\ge0,\qquad r\le a/4.
\]

### 3.1 The scalar modulus calculation

The private source lemma `modulus` assumes \(|x|\le t\) and proves
\[
|1-\exp x|\le t\exp t.
\]
In particular \(t\ge0\). For the upper side of \(\exp x-1\),
\[
\exp x-1\le\exp t-1\le t\exp t,
\]
where the last inequality follows from
\(\exp(-t)\ge1-t\) after multiplication by \(\exp t\).
For the opposite side,
\[
1-\exp x\le1-\exp(-t)\le t\le t\exp t.
\]
Both inequalities retain the same \(t\exp t\).

### 3.2 The kernel loss is exactly \(C r(4/a)\) at rate \(a/2\)

For arbitrary \(i,j\), use the source's local real numbers
\[
\begin{aligned}
d&=\operatorname{separation}(l(i),l(j)),\\
v&=\operatorname{separation}x\,(l(i)),\\
w&=\operatorname{separation}x\,(l(j)).
\end{aligned}
\]
The triangle inequality gives \(d\ge0\) and \(|v-w|\le d\). Hence
\[
|1-\exp(r(v-w))|\le rd\,\exp(rd).
\]
The two elementary payments are
\[
d\le\frac4a\exp\!\left(\frac a4d\right),
\qquad
\exp(rd)\le\exp\!\left(\frac a4d\right).
\]
The first follows from \(1+(a/4)d\le\exp((a/4)d)\);
the second uses \(r\le a/4\).
Their complete product is
\[
\begin{aligned}
|S(i,j)-\operatorname{tilt}r\,l\,x\,S(i,j)|
&=|1-\exp(r(v-w))|\,|S(i,j)|\\
&\le r d\,\exp(rd)\,C\exp(-ad)\\
&\le
C r\,\frac4a\,
\exp\!\left(\frac a4d+\frac a4d-ad\right)\\
&=C r\,\frac4a\,\exp\!\left(-\frac a2d\right).
\end{aligned}
\]
Thus the exact source conclusion is
\[
\operatorname{Sealed}l\,(a/2)\,
\bigl(S-\operatorname{tilt}r\,l\,x\,S\bigr)\,
\left(Cr\,\frac4a\right).
\]
The two full row/column sums of this perturbation cost at most
\[
C r\,\frac4a\,K\,\operatorname{countCost}(a/2).
\]

Source: `Push/STATIONARY_UNIFORM/Resolvent.lean`,
`tilt`, `modulus` and `Sealed.tilt`.

## 4. The half-gap and the complete inverse

The source chooses, before the center and kernel legs,
\[
\operatorname{tiltWidth}K\,M\,a\,C
=\min\!\left(
\frac a4,\
\frac{M}{
 2\left(1+C\frac4a\,K\,\operatorname{countCost}(a/2)\right)}
\right).
\]
For \(M>0\), \(a>0\), \(C\ge0\) and every natural \(K\), this
number is strictly positive. The exact evaluated counting factor is
\[
\operatorname{countCost}(a/2)
=\frac{737280\,\exp(a)}{a^6},
\qquad
C\frac4a K\,\operatorname{countCost}(a/2)
=\frac{2949120\,C K\,\exp(a)}{a^7}.
\]
Therefore the same source definition can be written
\[
\operatorname{tiltWidth}K\,M\,a\,C
=
\min\!\left(
\frac a4,\
\frac{M}{
2\left(1+2949120\,C K\,\exp(a)/a^7\right)}
\right).
\]

For the source's \(r=\operatorname{tiltWidth}K\,M\,a\,C\),
\[
\begin{aligned}
C r\,\frac4a\,K\,\operatorname{countCost}(a/2)
&\le
\frac{M}{2}
\frac{C\frac4a K\,\operatorname{countCost}(a/2)}
 {1+C\frac4a K\,\operatorname{countCost}(a/2)}\\
&\le M/2.
\end{aligned}
\]
Combining Section 3 with `Charge.transfer` proves, for every center
\(x\),
\[
\operatorname{Charge}
\left(\operatorname{tilt}
  (\operatorname{tiltWidth}K\,M\,a\,C)\,l\,x\,S\right)
(M/2).
\]
This is `tiltedCharge`. The tilted matrix need not be self-adjoint.

### 4.1 Whole-operator formulation of the inverse step

Keep the source's \(r=\operatorname{tiltWidth}K\,M\,a\,C\),
\(m=M/2\), and
\[
w(b)=\exp\!\bigl(r\,\operatorname{separation}x\,(l(b))\bigr),
\qquad
T=\operatorname{tilt}r\,l\,x\,S.
\]
Every value of \(w\) is positive. The corresponding complete diagonal
multiplication is invertible, and its full operator identity is
\[
T=
\operatorname{Matrix.diagonal}(w)\,
S\,\operatorname{Matrix.diagonal}(w)^{-1}.
\]
The identity is precisely the cancellation of the two exponential
weights in the source's `ht` calculation. It involves all native labels
and an invertible change of weight.

If `IsUnit S.det` holds, this identity gives
\[
T^{-1}=
\operatorname{Matrix.diagonal}(w)\,
S^{-1}\,\operatorname{Matrix.diagonal}(w)^{-1}.
\]
Applying the complete-vector calculation in Section 2.1 to
`Charge T (M/2)` yields, for every complete \(v\),
\[
\operatorname{dotProduct}(T^{-1}*_{\!v}v,T^{-1}*_{\!v}v)
\le\frac4{M^2}\operatorname{dotProduct}(v,v).
\]
This is the analytic inverse estimate.

The source's native finite-dimensional kernel-read realization of this
estimate, with center \(x=l(j)\), gives simultaneously for every
\(i,j\)
\[
\begin{aligned}
&\exp\!\bigl(
\operatorname{tiltWidth}K\,M\,a\,C\,
\operatorname{separation}(l(i),l(j))
\bigr)\,|S^{-1}(i,j)|
\le (M/2)^{-1}.
\end{aligned}
\]
This realization is the remaining native identity inside
`inverse_sealed`: the literal implementation uses the inverse-column
equation, positive counting pairing and its single-read bound.
Its complete proof body has been read, but no component field or
restricted field is introduced here.
The final all-kernel result is
\[
\boxed{
\operatorname{Sealed}l\,
(\operatorname{tiltWidth}K\,M\,a\,C)\,
S^{-1}\,\frac2M .
}
\]

### 4.2 Exact hypothesis boundary

`inverse_sealed` requires:
\[
\begin{gathered}
\iota\ \text{finite with decidable equality},\quad
n:\operatorname{Side},\quad l:\iota\to\operatorname{Site}n,\\
\operatorname{Sealed}l\,a\,S\,C,\quad
M>0,\quad a>0,\quad C\ge0,\quad
\operatorname{Charge}S\,M,\quad
\operatorname{Multiplicity}l\,K,\quad
\operatorname{IsUnit}(\det S).
\end{gathered}
\]
Self-adjointness is not among these hypotheses.
When it is supplied by the physical Hessian, `Charge.positive`
produces positive definiteness and \(\det S>0\), hence the required
invertibility.

The constants are independent of \(\#\iota\) and \(n\) once the displayed
\(M,a,C,K\) are fixed. The theorem makes no claim that the resulting
decay rate alone pays every later loop summability budget. The source
explicitly uses it for the local implicit-field estimates.

Source: `Push/STATIONARY_UNIFORM/Resolvent.lean`,
`tiltWidth`, `tiltWidth_pos`, `tiltedCharge`,
`inverse_sealed` and `Charge.positive`.

## 5. The complete shifted Green estimate

`Progress/STATIONARY_SCENES/Green.lean` supplies a second form of the
weighted argument. Its original site map is
\(a:\iota\to\operatorname{Site}f\), its full matrix is
\(M:\operatorname{Matrix}\iota\,\iota\,\mathbb R\), and \(r\) is now
the coercivity lower bound. These are the source's local names in this
section; they do not change the meanings of the earlier declarations.

The source defines
\[
\begin{aligned}
\operatorname{wt}\eta\,x\,y
 &=\exp(\eta\,\operatorname{separation}x\,y),\\
\operatorname{Rows}a\,b\,A\,\eta\,C
 &\Longleftrightarrow
 \forall i,\quad\sum_j
 \operatorname{wt}\eta\,(a(i))\,(b(j))\,|A(i,j)|\le C,\\
\operatorname{Both}a\,b\,A\,\eta\,C\,D
 &\Longleftrightarrow
 \operatorname{Rows}a\,b\,A\,\eta\,C
 \ \land\
 \operatorname{Rows}b\,a\,A^{\mathsf T}\,\eta\,D,\\
\operatorname{Bottom}M\,r
 &\Longleftrightarrow
 \forall v,\quad
 r\,\operatorname{dotProduct}(v,v)
 \le\operatorname{dotProduct}(v,M*_{\!v}v).
\end{aligned}
\]
All internal indices in these row sums range over the full stated finite
types. For \(\eta\ge0\), the triangle inequality gives
\[
\operatorname{wt}\eta\,x\,z
\le\operatorname{wt}\eta\,x\,y\,
   \operatorname{wt}\eta\,y\,z.
\]
Consequently the full weighted-row calculus has
\[
\begin{gathered}
\operatorname{Rows}a\,b\,A\,\eta\,C,\quad
\operatorname{Rows}b\,d\,B\,\eta\,D,\quad D\ge0\\
\Longrightarrow
\operatorname{Rows}a\,d\,(AB)\,\eta\,(CD).
\end{gathered}
\]
This follows by the complete internal-index sum, the displayed weight
inequality, interchange of the two finite sums, and the two supplied
row bounds. Addition costs \(C+D\); scalar multiplication by \(u\)
costs \(|u|C\).

### 5.1 The fractional exponential loss

The original scalar lemma `dip` has
\[
0\le\theta\le1,\qquad -\theta D\le u\le\theta D.
\]
Convexity of the exponential gives
\[
\exp(\theta D)
\le\theta\exp D+(1-\theta).
\]
Since both \(u\) and \(-u\) are at most \(\theta D\),
\[
\exp u-1\le\theta(\exp D-1)\le\theta\exp D,
\]
and
\[
1-\exp u
\le\exp(-u)-1
\le\theta(\exp D-1)
\le\theta\exp D.
\]
The first inequality in the second line is equivalent, after
multiplication by the positive \(\exp u\), to
\((\exp u-1)^2\ge0\). Thus
\[
|\exp u-1|\le\theta\exp D.
\]
The lemma has no additional separate premise \(D\ge0\).

With \(\eta\ge0\), both distance triangle inequalities place
\[
u=\theta\eta
\bigl(\operatorname{separation}i\,z
     -\operatorname{separation}j\,z\bigr)
\]
between
\(-\theta\eta\operatorname{separation}i\,j\) and
\(\theta\eta\operatorname{separation}i\,j\).
`diminishing` therefore proves, for every \(i,j,z\),
\[
\boxed{
\left|
\frac{\operatorname{wt}(\theta\eta)\,i\,z}
     {\operatorname{wt}(\theta\eta)\,j\,z}
-1\right|
\le\theta\,\operatorname{wt}\eta\,i\,j .
}
\]
This includes \(\eta=0\) and \(\theta=0\).

### 5.2 The shift cancels from the perturbation

The precise hypotheses of `Green.inverse` are
\[
\begin{gathered}
\eta\ge0,\quad r>0,\quad
0\le\theta\le1,\quad\theta C\le r/2,\\
M^{\mathsf T}=M,\quad
\operatorname{Bottom}M\,r,\quad
\operatorname{Both}a\,a\,M\,\eta\,C\,C,\\
u\in\mathbb R,\qquad u\ge0.
\end{gathered}
\]
There is no additional explicit premise \(C>0\) in this generic
theorem. The active wrapper below supplies a strictly positive price.
Finite empty index types are included.

Retain the source's
\[
A=M+u\,1,\qquad c=\min(1,r/2).
\]
For every complete \(v\),
\[
\begin{aligned}
\operatorname{dotProduct}(v,A*_{\!v}v)
&=\operatorname{dotProduct}(v,M*_{\!v}v)
  +u\,\operatorname{dotProduct}(v,v)\\
&\ge(r+u)\operatorname{dotProduct}(v,v).
\end{aligned}
\]
Self-adjointness and \(r+u>0\) give
\(\det A>0\), \(AA^{-1}=1\), and \(A^{-1}A=1\).

For the source's arbitrary \(j\), use its complete positive weight
\[
s(l)=\operatorname{wt}(\theta\eta)\,(a(l))\,(a(j)).
\]
Its perturbation \(F\) is exactly
\[
F(k,l)=A(k,l)\left(\frac{s(k)}{s(l)}-1\right).
\]
Equivalently, on the full operator,
\[
A+F=
\operatorname{Matrix.diagonal}(s)\,
A\,\operatorname{Matrix.diagonal}(s)^{-1}.
\]
The shift \(u1\) commutes with this invertible diagonal multiplication,
so
\[
F=
\operatorname{Matrix.diagonal}(s)\,
M\,\operatorname{Matrix.diagonal}(s)^{-1}-M.
\]
It has no \(u\)-dependent cost.
The source's all-kernel estimate is
\[
|F(k,l)|
\le\theta\,
 \operatorname{wt}\eta\,(a(k))\,(a(l))\,|M(k,l)|.
\]
For a diagonal read the multiplier is \(1-1=0\); for every other read
the shift is absent and Section 5.1 applies.

Both full row and column sums of \(F\) are at most
\(\theta C\le r/2\). The native full Schur inequality
`Green.schur` then gives, for every complete \(w\),
\[
\left|\operatorname{dotProduct}(w,F*_{\!v}w)\right|
\le \frac r2\operatorname{dotProduct}(w,w).
\]
Therefore
\[
\begin{aligned}
\operatorname{dotProduct}(w,(A+F)*_{\!v}w)
&\ge
(r+u)\operatorname{dotProduct}(w,w)
-\frac r2\operatorname{dotProduct}(w,w)\\
&=\left(\frac r2+u\right)\operatorname{dotProduct}(w,w)\\
&\ge c(1+u)\operatorname{dotProduct}(w,w).
\end{aligned}
\]
The last coefficient is exactly justified by
\[
c(1+u)=c+cu\le r/2+u,
\qquad c\le r/2,\quad c\le1,\quad u\ge0.
\]
Here \(c>0\). Again, self-adjointness of \(A+F\) is unnecessary.

### 5.3 Uniformity in every nonnegative shift

The complete-vector inverse argument of Section 2.1 applies to
this weighted operator with lower bound \(c(1+u)\).
The same native finite-dimensional all-kernel-read identity used by
the source's private `one_entry` then yields its literal conclusion:
\[
\begin{gathered}
(M+u1)(M+u1)^{-1}=1,\qquad
(M+u1)^{-1}(M+u1)=1,\\
\forall i,j,\qquad
\operatorname{wt}(\theta\eta)\,(a(i))\,(a(j))\,
\left|(M+u1)^{-1}(i,j)\right|
\le
\frac1{\min(1,r/2)(1+u)}.
\end{gathered}
\]
The rate \(\theta\eta\) and the factor \(\min(1,r/2)\) are fixed
before \(u\). No upper bound on \(u\) is imposed.
The native inverse-column realization is read and retained as the
same finite-dimensional identity boundary as in Section 4.1.
The complete operator perturbation, its row/column payment, and
the \(c(1+u)\) lower bound have been derived above.

Source: `Progress/STATIONARY_SCENES/Green.lean`,
`wt`, `Rows`, `Both`, `Bottom`, `Rows.multiply`,
`Rows.plus`, `Rows.pay`, `dip`, `diminishing`,
`schur`, `one_entry` and `inverse`.

## 6. The active uncut Hessian wrapper

In `Planned/STATIONARY_JET_PORT/Laplacian.lean` the source's
\(r>0\) is again an exponential decay rate, \(M>0\) is the
coercivity bound, \(C>0\) is a kernel price, and \(K\) is the
actual multiplicity.
Here \(A\) acts on the full finite index type \(\tau\), and
\(l:\tau\to\operatorname{Site}n\).
Its exact definitions are
\[
\begin{aligned}
\operatorname{console}r\,C\,K
 &=1+C K\,\operatorname{countCost}(r/2),\\
\operatorname{diminish}r\,M\,C\,K
 &=\min\left(1,\frac{M/2}{\operatorname{console}r\,C\,K}\right),\\
\operatorname{groundRate}r\,M\,C\,K
 &=\operatorname{diminish}r\,M\,C\,K\,(r/2),\\
\operatorname{grounding}M
 &=\bigl(\min(1,M/2)\bigr)^{-1},\\
\operatorname{ruling}r\,M\,C\,K
 &=\min\bigl(r,\operatorname{groundRate}r\,M\,C\,K\bigr).
\end{aligned}
\]
Every displayed rate and price is strictly positive under these
hypotheses. In particular
\[
\operatorname{console}r\,C\,K
=1+\frac{737280\,C K\,\exp(r)}{r^6}.
\]

The full `Sealed l r A C` hypothesis implies, by
`Sealed.weighted` at \(r/2\),
\[
\operatorname{Both}l\,l\,A\,(r/2)\,
(\operatorname{console}r\,C\,K)\,
(\operatorname{console}r\,C\,K).
\]
This is `ticketBoth`; the added \(1\) keeps the price positive even
for an empty carrier or zero multiplicity.
The source's diminution satisfies
\[
0<\operatorname{diminish}r\,M\,C\,K\le1,
\qquad
\operatorname{diminish}r\,M\,C\,K\,
\operatorname{console}r\,C\,K\le M/2.
\]
These are precisely the hypotheses of Section 5 after the source
substitution
\[
\eta=r/2,\quad
\theta=\operatorname{diminish}r\,M\,C\,K,\quad
\text{coercivity bound }M.
\]

### 6.1 The complete field domain

The source's `ground` and `rebuild` also expose an embedding
parameter. In this unit use only its exact original identity choice
`Function.Embedding.refl τ`. Consequently the actual operator is
the entire
\[
S=A+u1,\qquad u\ge0.
\]
No altered field domain is used.
Under
\[
A^{\mathsf T}=A,\quad
\operatorname{Charge}A\,M,\quad
\operatorname{Sealed}l\,r\,A\,C,\quad
\operatorname{Multiplicity}l\,K,
\]
the complete conclusions are
\[
\begin{gathered}
\operatorname{Charge}S\,(M+u),\qquad
S^{\mathsf T}=S,\qquad \det S>0,\qquad
S^{-1}S=1,\quad SS^{-1}=1,\\
\operatorname{Sealed}l\,
  (\operatorname{groundRate}r\,M\,C\,K)\,
  S^{-1}\,
  \frac{\operatorname{grounding}M}{1+u},\\
\forall v,\qquad
\operatorname{dotProduct}(S^{-1}*_{\!v}v,S^{-1}*_{\!v}v)
\le\frac{\operatorname{dotProduct}(v,v)}{(M+u)^2}.
\end{gathered}
\]
The last denominator is the full unweighted charge \(M+u\);
the weighted kernel bound has the different exact coefficient
\(\operatorname{grounding}M/(1+u)\).
Both bounds hold on the same entire operator.

Source: `Planned/STATIONARY_JET_PORT/Laplacian.lean`,
`console`, `diminish`, `groundRate`, `grounding`,
`ticketBoth`, `ground` and `ruling`.

## 7. Every derivative leg and the unchanged shift

The original input function in `rebuild` is
\[
F:\operatorname{Positions}\iota
\longrightarrow\operatorname{Matrix}\tau\,\tau\,\mathbb R,
\]
with finite \(\iota,\tau\), maps
\[
m:\iota\to\operatorname{Site}n,\qquad
l:\tau\to\operatorname{Site}n,
\]
and anchor \(x:\operatorname{Positions}\iota\).
`bornMatrix F x` is the source's analyticity condition on every
native matrix read at this same anchor.
The original `entry` reads an iterated derivative using its complete
list of native direction labels; it carries no factorial division.
No derivative slot is omitted in the following contracts.

For an original list \(q:\operatorname{Fin}k\to\iota\),
\[
\operatorname{spanSites}m\,(l(i))\,q
=\sum_{v:\operatorname{Fin}k}
 \operatorname{separation}(l(i),m(q(v))).
\]
Thus the all-leg meaning of
`Cable m l l none r N F x C` is exactly
\[
\begin{aligned}
\forall i,j:\tau\ \forall k\le N\ \forall q:\operatorname{Fin}k\to\iota,
\qquad&
\left\|\operatorname{entry}
       (y\mapsto F(y)(i,j))\,x\,q\right\|\\
&\le C\exp\left(
-r\left[
\operatorname{separation}(l(i),l(j))
+\operatorname{spanSites}m\,(l(i))\,q
\right]\right).
\end{aligned}
\]
This includes \(k=0\), when it supplies `Sealed l r (F x) C`.
The physical full-tensor/native-read identity and the native
finite-dimensional differentiability representation are retained source
identities. The derivative tensor itself is not changed.

### 7.1 The exact positive-order shift identity

Take only the complete identity embedding as in Section 6.
For the source function `caisson` one then has
\[
\operatorname{caisson}F\,u\,
 (\operatorname{Function.Embedding.refl}\tau)(y)
=F(y)+u1.
\]
The shift is constant in \(y\). For every original direction label
\(d\), the source's `shift_finger` states the germ equality
\[
\operatorname{finger}
 \left(\operatorname{caisson}F\,u\,
  (\operatorname{Function.Embedding.refl}\tau)\right)d
=^{\mathcal N(x)}
\operatorname{finger}F\,d.
\]
It is obtained by differentiating the full matrix sum and setting the
derivative of \(u1\) to zero.
The literal `shift_finger` statement gives the germ for every original
row and column. Since \(\tau\) is finite, their finite intersection
gives the displayed whole-matrix germ on one common neighborhood.
Every further iterated derivative of these germs agrees as well.
The same supplied `Cable` invoice therefore pays all the positive-order
derivatives, independently of \(u\).

The full inverse derivative identity used by `inverse_lines` is
\[
\operatorname{finger}(y\mapsto F(y)^{-1})d
=^{\mathcal N(x)}
 \left(y\mapsto
 -F(y)^{-1}\,
  (\operatorname{finger}F\,d)(y)\,
  F(y)^{-1}\right)
\]
when `bornMatrix F x` and \(\det F(x)\ne0\).
This is the source's `inverse_germ`. It retains the two entire inverse
operators and the entire differentiated operator between them.

### 7.2 Exact order-dependent rates and prices

The source's definitions are
\[
\begin{aligned}
\operatorname{slip}N\,a
 &=\frac{a}{2(N+2)},\\
\operatorname{weakLine}a\,0&=a,\\
\operatorname{weakLine}a\,(k+1)
 &=\operatorname{slip}k\,
   \bigl(\operatorname{slip}k\,(\operatorname{weakLine}a\,k)\bigr)\\
 &=\frac{\operatorname{weakLine}a\,k}{4(k+2)^2}.
\end{aligned}
\]
Induction gives the exact closed expression
\[
\boxed{\displaystyle
\operatorname{weakLine}a\,k
=\frac{a}{4^k((k+1)!)^2}.}
\]
Indeed its successor denominator is
\[
4^k((k+1)!)^2\,4(k+2)^2
=4^{k+1}((k+2)!)^2.
\]
This is an elementary rederivation of the source recursion, not a
new source declaration.

The full multiplication price is
\[
\begin{aligned}
\operatorname{partitionsBill}N
 &=\sum_{i=0}^{N}
   \#\operatorname{OrderedFinpartition}i,\\
\operatorname{fusion}N
 &=\operatorname{partitionsBill}N\,
   \bigl(\operatorname{unitTwo}N\,2^N\bigr),\\
\operatorname{conductor}N\,K\,a
 &=\operatorname{fusion}N
   \bigl(1+K\,\operatorname{countCost}(a/2)\bigr).
\end{aligned}
\]
Here `unitTwo N` is exactly the positive scalar choice supplied by
`twoJetPurchase` for the original scalar multiplication map on its
closed unit ball. Its finite-order compact analytic bound is retained
as an input, with its source choice unchanged.

The inverse-line price is the complete recursion
\[
\operatorname{lineCost}a\,C\,D\,K\,0=D,
\]
\[
\begin{aligned}
\operatorname{lineCost}a\,C\,D\,K\,(k+1)
={}&\operatorname{lineCost}a\,C\,D\,K\,k\\
&+\operatorname{lineCost}a\,C\,D\,K\,k\,
 C\,
 \operatorname{conductor}k\,K\,(\operatorname{weakLine}a\,k)\\
&\quad\cdot
 \operatorname{lineCost}a\,C\,D\,K\,k\,
 \operatorname{conductor}k\,K\,
   \bigl(\operatorname{slip}k\,(\operatorname{weakLine}a\,k)\bigr).
\end{aligned}
\]
For \(a,C,D>0\) it is positive at every finite order.
The first summand pays all previous orders. The second pays the
complete product in the inverse derivative identity using the two
original matrix multiplication estimates.

For precision, the generic `inverse_lines` declaration uses its
original local names
\[
M:\operatorname{Positions}\iota\longrightarrow
  \operatorname{Matrix}\tau\,\tau\,\mathbb R,\qquad
l:\iota\longrightarrow\operatorname{Site}n,\qquad
m:\tau\longrightarrow\operatorname{Site}n.
\]
Here \(M\) is the matrix-valued function in that declaration.
Its input-site and matrix-site maps are \(l,m\), respectively.
For finite \(\iota,\tau\) and decidable equality on \(\tau\), its
complete premises are
\[
\begin{gathered}
\operatorname{bornMatrix}M\,x,\qquad
\det M(x)\ne0,\qquad \operatorname{Multiplicity}m\,K,\\
a>0,\quad C>0,\quad D>0,\quad
\operatorname{energy}\in\mathbb R,\quad
1\le\operatorname{energy},\\
\operatorname{Sealed}m\,a\,(M(x))^{-1}
  (D/\operatorname{energy}),\\
\forall v:\mathbb N,\ v<N,\quad
\forall d:\iota,\quad
\operatorname{Cable}l\,m\,m\,(\operatorname{some}(l(d)))\,a\,v\,
  (\operatorname{finger}M\,d)\,x\,C.
\end{gathered}
\]
The last premise retains the additional original derivative leg
\(d\) as the source mark, on the same function, anchor and parameters.
The zeroth value of \(M(x)\) itself is not charged to \(C\).
The conclusion for every \(k\le N\) is exactly
\[
\begin{aligned}
\operatorname{Cable}l\,m\,m\,\operatorname{none}\,
 &(\operatorname{weakLine}a\,k)\,k\,
 (y\mapsto(M(y))^{-1})\,x\\
 &\left(
  \frac{\operatorname{lineCost}a\,C\,D\,K\,k}
       {\operatorname{energy}}
 \right).
\end{aligned}
\]
In the induction the source's `energy` is this same number at every
order.
Each inverse factor costs
\(\operatorname{lineCost}a\,C\,D\,K\,k/\operatorname{energy}\).
The newest positive-order product therefore has two such denominators.
The exact inequality
\[
\frac1{\operatorname{energy}^2}
\le\frac1{\operatorname{energy}}
\qquad(\operatorname{energy}\ge1)
\]
retains one denominator in the returned invoice.
The finite partition/tensor multiplication and germ calculus
in `Cable.multiply` and `inverse_lines` are the earlier analytic
Taylor unit's suppliers; they are not claimed newly reproduced here.
This section checks their complete constants, all-leg statement and
actual shifted use.

### 7.3 The literal complete-domain output

Return to the `rebuild` variables of Section 7:
\(F\) is the full matrix-valued function, \(m\) its input-site map,
\(l\) its matrix-site map, and \(M\) the positive coercivity bound.
Under the hypotheses of Section 6 at \(F(x)\), together with
`bornMatrix F x` and `Cable m l l none r N F x C`, for every real
\(u\ge0\) the source returns analyticity of
\[
y\longmapsto(F(y)+u1)^{-1}
\]
at \(x\). For every \(k\le N\), it returns
\[
\begin{aligned}
\operatorname{Cable}m\,l\,l\,\operatorname{none}\,
 &\bigl(\operatorname{weakLine}
       (\operatorname{ruling}r\,M\,C\,K)\,k\bigr)\,k\\
 &\bigl(y\mapsto(F(y)+u1)^{-1}\bigr)\,x\\
 &\left(
 \frac{
  \operatorname{lineCost}
   (\operatorname{ruling}r\,M\,C\,K)\,
   C\,(\operatorname{grounding}M)\,K\,k
 }{1+u}
 \right).
\end{aligned}
\]
Every native row, column and derivative list in that `Cable` remains
universally quantified. The unweighted inverse energy bound with
denominator \((M+u)^2\), positive determinant, two-sided inverse and
zeroth weighted kernel from Section 6 are returned alongside it.

The rate `ruling` pays both needs:
\[
\operatorname{ruling}r\,M\,C\,K\le r,\qquad
\operatorname{ruling}r\,M\,C\,K
\le\operatorname{groundRate}r\,M\,C\,K.
\]
The first weakens the original differentiated-matrix invoice;
the second weakens the complete inverse's zeroth-order invoice.
There is no comparison to an unpurchased complex strip in this argument.

Source: `Planned/STATIONARY_JET_PORT/Cable.lean`,
`Cable`, `bornMatrix`, `slip`, `conductor` and
`Cable.multiply`;
`Jets.lean`, `partitionsBill`, `unitTwo` and `fusion`;
`Identities.lean::inverse_germ`;
`Lines.lean`, `weakLine`, `lineCost` and `inverse_lines`;
`Laplacian.lean::rebuild` and `Pack.lean::shift_finger`.

## 8. The exact Receipt and actual physical consumer

### 8.1 Mass \(m/2\), amplitude \(4/m\), and the sup price

The generic physical-input record is the original
\[
h:\operatorname{Receipt}l\,a\,N\,K\,C\,r\,m\,f,
\]
where \(l:\iota\oplus\tau\to\operatorname{Site}n\),
\(f:\operatorname{Positions}(\iota\oplus\tau)\to\mathbb R\), and
\[
\begin{gathered}
\operatorname{Multiplicity}l\,K,\quad
m>0,\ r>0,\ a>0,\ C>0,\quad 3\le N,\\
\forall x\in\operatorname{ball}(0,r),\quad
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}f\,x
\ \land\ \operatorname{Scatter}l\,a\,N\,f\,x\,C,\\
\operatorname{Charge}(\operatorname{block}f\,0)\,m,\qquad
\operatorname{Slope}f\,0=0.
\end{gathered}
\]
The full fluctuation derivative operator `block f` and the complete
score are the same ones used in the accepted stationary branch unit.
The symbol `block` here is the source's actual fluctuation Hessian,
not a newly chosen matrix restriction.

The exact purchased radius is
\[
\operatorname{reserveH}K\,C\,a\,r\,m
=
\min\left(
\frac r2,\
\frac{m}{2\left(1+C(K\,\operatorname{countCost}a)^2\right)}
\right).
\]
For every
\[
p\in\operatorname{closedBall}
 \left(0,\operatorname{reserveH}K\,C\,a\,r\,m\right),
\]
`Receipt.snaps` supplies
\[
\operatorname{Charge}(\operatorname{block}f\,p)\,(m/2).
\]
The scalar variation calculation, reconstructed in the stationary
unit, spends at most
\[
\operatorname{reserveH}K\,C\,a\,r\,m\,
C(K\,\operatorname{countCost}a)^2\le m/2.
\]
The same `born` field supplies Hermitian symmetry and
`Sealed (l ∘ Sum.inr) a (block f p) C`.
Thus \(\det(\operatorname{block}f\,p)>0\).

The `inverse_sealed` substitution is exactly
\[
S=\operatorname{block}f\,p,\qquad
M=m/2,\qquad
\text{site map }l\circ\operatorname{Sum.inr}.
\]
The original amplitude and rate are therefore
\[
(m/2/2)^{-1}=\frac4m,
\]
\[
\begin{aligned}
\operatorname{tiltWidth}K\,(m/2)\,a\,C
&=
\min\left(
\frac a4,\
\frac{m}{
4\left(1+C\frac4a K\,\operatorname{countCost}(a/2)\right)}
\right)\\
&=
\min\left(
\frac a4,\
\frac{m}{
4\left(1+2949120\,C K\,\exp(a)/a^7\right)}
\right).
\end{aligned}
\]
Every kernel read satisfies
\[
\begin{aligned}
\left|(\operatorname{block}f\,p)^{-1}(i,j)\right|
\le\frac4m\,
\exp\Bigl(
&-\operatorname{tiltWidth}K\,(m/2)\,a\,C\\
&\cdot
\operatorname{separation}
 (l(\operatorname{Sum.inr}i))
 (l(\operatorname{Sum.inr}j))
\Bigr).
\end{aligned}
\]

The complete row sum and `rows_test` give
\[
\operatorname{inversePrice}K\,C\,a\,m
=1+\frac4m\,K\,
 \operatorname{countCost}
  \bigl(\operatorname{tiltWidth}K\,(m/2)\,a\,C\bigr),
\]
\[
\forall v:\operatorname{Positions}\tau,\qquad
\left\|(\operatorname{block}f\,p)^{-1}*_{\!v}v\right\|
\le\operatorname{inversePrice}K\,C\,a\,m\,\|v\|.
\]
The corresponding complete counting bound is
\[
\begin{aligned}
&\operatorname{dotProduct}
 \left(
  (\operatorname{block}f\,p)^{-1}*_{\!v}v,\
  (\operatorname{block}f\,p)^{-1}*_{\!v}v
 \right)\\
&\qquad\le\frac4{m^2}\operatorname{dotProduct}(v,v).
\end{aligned}
\]
Its denominator is from the unweighted mass \(m/2\).
It is not the square of the looser weighted kernel amplitude \(4/m\).

### 8.2 Actual full score, purchase order and all periods

Return to the physical source variables
\[
\begin{gathered}
G:\operatorname{Gauge},\quad c,f:\operatorname{Side},\quad
S:\operatorname{StepData}c\,f,\quad
B:\operatorname{Forest}S.\operatorname{ratio},\\
t:S.\operatorname{Choices},\quad
p:\operatorname{Clip},\quad R:\operatorname{PathData}G,\quad
Q:\operatorname{KernelChoices},\\
\mu,C,\Lambda:\mathbb R,\quad N,j:\mathbb N,\quad
A:\operatorname{Before}G\,\mu\,C\,j\,Q\,(N+3).
\end{gathered}
\]
The exact physical hypotheses are
\[
R.\operatorname{Bounds}p\,\mu\,C\,\Lambda,\qquad
\operatorname{Larger}S,\qquad
S.\operatorname{patch}.J=j,\qquad S.\operatorname{kernel}=Q.
\]
The complete `PathData` includes its row, loop, cubic and quartic
families. All their original bounds remain required.

Use the source's \(Y=A.\operatorname{tables}p\,S.\operatorname{patch}\).
Its entire price tuple is
\[
\begin{aligned}
Y.\operatorname{value}
&=\operatorname{allCost}G\,(N+3)\,A.Z\,A.X\,\mu\,C\,
 A.\operatorname{lc}\,A.W\,p\,S.\operatorname{patch}\,Q,\\
Y.\operatorname{initial}
&=\operatorname{paidRadius}G\,(N+3)\,A.Z\,A.\operatorname{lc}\,
 A.D\,A.\delta\,A.r\,S.\operatorname{patch}\,Q,\\
Y.\operatorname{width}
&=\operatorname{weaker}(N+3)
 \left(\operatorname{entryWidth}(N+3)\,
              S.\operatorname{patch}.L\,\mu\right),\\
Y.\operatorname{gap}
&=\operatorname{zeroGap}S.\operatorname{patch}\,Q\,p\,A.c_1\,A.c_2,\\
Y.\operatorname{coords}
&=\operatorname{townCost}G.
\end{aligned}
\]
These are source functions with all their actual arguments.
Their production is the preceding stationary unit's bounded task.
In particular `townCost` is the supplied upper bound on labels per
site, not the total dimension.

`Before.receipt` gives this same function and these same parameters:
\[
\begin{aligned}
\operatorname{Receipt}
&(\operatorname{address}B\,G)\,
 Y.\operatorname{width}\,(N+3)\,Y.\operatorname{coords}\,
 Y.\operatorname{value}\,Y.\operatorname{initial}\,
 Y.\operatorname{gap}\,
 (\operatorname{priced}B\,t\,p\,R).
\end{aligned}
\]
Its price purchase `pre_order` precedes the block side, torus period,
forest, path record and physical background. The subsequent table
depends on the actual patch and clip. Period independence means that
these same displayed prices apply to every later period and forest
satisfying the physical premises. It does not remove their displayed
patch, block-side or clip dependence.

For every complete pair
\[
x:\operatorname{Positions}(\operatorname{Primary}c\,G),\qquad
v:\operatorname{Positions}(\operatorname{Key}B\,G)
\]
with
\[
\operatorname{meetVar}x\,v
\in\operatorname{closedBall}(0,Y.\operatorname{safety}),
\quad
Y.\operatorname{safety}
=\operatorname{reserveH}
 Y.\operatorname{coords}\,Y.\operatorname{value}\,
 Y.\operatorname{width}\,Y.\operatorname{initial}\,
 Y.\operatorname{gap},
\]
the source's full physical operator is
\[
L=
\operatorname{hessian}B\,t\,p\,R\,
 (\operatorname{tint}G\,(\operatorname{Body}1\,c)\,x)\,
 (\operatorname{tint}G\,B.\operatorname{Free}\,v).
\]
Here `tint` is the original invertible full-field realization on the
complete coarse one-form input and the complete forest fluctuation
space, respectively. The index types are exactly
`Primary c G = Body 1 c × G.ColorIndex` and
`Key B G = B.Free × G.ColorIndex`.
The native `block_congr` identifies this entire \(L\) with the
`block` in Section 8.1.
`Before.full_pack` returns
\[
\begin{gathered}
L^{\mathsf T}=L,\quad \det L>0,\quad
\operatorname{Charge}L\,(Y.\operatorname{gap}/2),\\
\operatorname{Sealed}
 (\operatorname{address}B\,G\circ\operatorname{Sum.inr})\,
 Y.\operatorname{width}\,L\,Y.\operatorname{value},\\
\operatorname{Sealed}
 (\operatorname{address}B\,G\circ\operatorname{Sum.inr})\,
 Y.\operatorname{rate}\,L^{-1}\,
 \frac4{Y.\operatorname{gap}},\\
\forall w,\quad
\|L^{-1}*_{\!v}w\|
\le Y.\operatorname{inverse}\,\|w\|,\\
\forall w,\quad
\operatorname{dotProduct}(L^{-1}*_{\!v}w,L^{-1}*_{\!v}w)
\le\frac4{Y.\operatorname{gap}^2}
     \operatorname{dotProduct}(w,w),
\end{gathered}
\]
where the actual source fields are
\[
\begin{aligned}
Y.\operatorname{rate}
&=\operatorname{tiltWidth}
 Y.\operatorname{coords}\,(Y.\operatorname{gap}/2)\,
 Y.\operatorname{width}\,Y.\operatorname{value},\\
Y.\operatorname{inverse}
&=\operatorname{inversePrice}
 Y.\operatorname{coords}\,Y.\operatorname{value}\,
 Y.\operatorname{width}\,Y.\operatorname{gap}.
\end{aligned}
\]
The complete pair is quantified before the Hessian is evaluated.

### 8.3 Every joint leg feeds the actual Taylor service

`Counter.background` uses the original function
\[
\operatorname{acq}(B:=B)\,t\,p\,R(y)
=
\operatorname{hessian}B\,t\,p\,R\,
 (\operatorname{paint}B\,G(y)).1\,
 (\operatorname{paint}B\,G(y)).2.
\]
The physical forest argument is the same \(B\) fixed above.
`paint` is the source's equivalence onto the full input/fluctuation
pair; its two fields retain both complete arguments.
`block_identity` proves the same-operator equality on the analytic
neighborhood supplied by `Receipt.born`.

At every
\[
v:\operatorname{Positions}(\operatorname{Joint}B\,G),
\qquad
v\in\operatorname{closedBall}(0,Y.\operatorname{safety}),
\]
the actual `Counter.background` body invokes `establish` with
\[
\begin{aligned}
\text{input map}&=\operatorname{account}B\,G,\\
\text{kernel map}&=\operatorname{account}B\,G\circ\operatorname{Sum.inr},\\
K&=Y.\operatorname{coords},\qquad
a=Y.\operatorname{width},\\
M&=Y.\operatorname{gap}/2,\qquad C=Y.\operatorname{value}.
\end{aligned}
\]
`account B G` is literally `Uniform.address B G`.
The original score order is \(N+3\); two Hessian slots leave its
`Cable` order \(N+1\). `makeCable` retains every remaining joint
derivative list at the same point. Thus the shifted whole-domain
inverse theorem of Section 7 is available at every \(k\le N+1\),
with no field leg removed.

For the subsequent on-branch statement, the additional premise is
exactly
\[
g:\operatorname{In}G\,c\longrightarrow\operatorname{AxisChart}G\,B,
\qquad A.\operatorname{Service}B\,p\,R\,g.
\]
The source uses its full invertible realization
\[
\operatorname{Uniform.station}g
=
(\operatorname{tint}G\,B.\operatorname{Free})^{-1}
\circ g\circ
\operatorname{tint}G\,(\operatorname{Body}1\,c),
\]
and
\[
\operatorname{curve}(\operatorname{Uniform.station}g)(x)
=\operatorname{meetVar}x\,(\operatorname{Uniform.station}g(x)).
\]
For every
\[
x:\operatorname{Positions}(\operatorname{Primary}c\,G),
\qquad
x\in\operatorname{ball}(0,Y.\operatorname{horizon}),
\]
`Before.Service.pricing` places this complete pair in
`closedBall 0 Y.safety`. The horizon is precisely
\[
Y.\operatorname{horizon}
=\operatorname{reserveX}
 Y.\operatorname{coords}\,Y.\operatorname{value}\,
 Y.\operatorname{width}\,Y.\operatorname{initial}\,
 Y.\operatorname{gap}.
\]
The source composes the same Hessian function with this same graph.
Its exact identity is
\[
\operatorname{inside}(B:=B)\,t\,p\,R\,g
=
\operatorname{acq}(B:=B)\,t\,p\,R
\circ\operatorname{curve}(\operatorname{Uniform.station}g).
\]
`Counter.service` retains the same mass
\(Y.\operatorname{gap}/2\) along the branch and buys the original
`transit` and `chargeBill` prices for all its derivative legs.
Their actual source arguments are
\[
\begin{aligned}
\operatorname{pathCost}Y\,k
&=\operatorname{curveCost}
 Y.\operatorname{coords}\,Y.\operatorname{value}\,
 Y.\operatorname{width}\,Y.\operatorname{gap}\,k,\\
\operatorname{pathRate}Y\,N
&=\operatorname{responseRate}
 Y.\operatorname{coords}\,(N+3)\,Y.\operatorname{value}\,
 Y.\operatorname{width}\,Y.\operatorname{gap},\\
\operatorname{transit}Y\,N
&=\operatorname{litSpan}(N+1)
  (\operatorname{pathRate}Y\,N)\,Y.\operatorname{width},\\
\operatorname{chargeBill}Y\,N
&=Y.\operatorname{value}\cdot
 \operatorname{machinist}(N+1)\,Y.\operatorname{coords}\,
  (\operatorname{pathCost}Y\,(N+1))\,Y.\operatorname{width}.
\end{aligned}
\]
The off-branch statement above does not assume
`A.Service B p R g`; only this composition step needs that branch.
The composition and full log-determinant tensor suppliers are recorded
in the earlier analytic Taylor unit. This unit closes their
zeroth weighted-inverse input and the exact shift payment.

Source: `Push/STATIONARY_UNIFORM/ImplicitRadius.lean`,
`Receipt`, `reserveH`, `inversePrice`, `Receipt.snaps` and
`Receipt.priced_inverse`;
`Paths.lean`, `Before`, `pre_order`, `ChartPrices`,
`Before.tables`, `Before.receipt`, `Before.full_pack` and
`block_congr`;
`Planned/STATIONARY_JET_PORT/InUse.lean`,
`acq`, `inside`, `block_identity`, `along_block`,
`Counter`, `Counter.background` and `Counter.service`.

## 9. Exact closure and remaining inputs

The reconstructed analytic steps and their actual consumers are:

| Source producer | Exact output retained here | Consumer |
|---|---|---|
| `Corona.box_size`, `Corona.halo_size`; `Uniform.decay_count` | Complete finite torus sum at most \(11520\exp(2a)/a^6\); no period or total field-dimension factor | `Multiplicity.count`; all complete row/column sums |
| `Uniform.Sealed.tilt` | Perturbation amplitude \(Cr(4/a)\), rate \(a/2\), for every center and every original pair of legs | `tiltedCharge` |
| `Uniform.tiltedCharge` | Same entire weighted operator, coercivity \(M/2\), exact `tiltWidth K M a C` | `inverse_sealed` |
| `Uniform.inverse_sealed` | Same complete inverse, all-kernel amplitude \(2/M\) | `Receipt.priced_inverse` |
| `StationaryScenes.Green.diminishing` and `Green.inverse` | Every shift \(u\ge0\), same rate chosen before \(u\), price \(1/[\min(1,r/2)(1+u)]\) | `JetPort.ground` |
| `JetPort.ground` and `JetPort.rebuild` at `Function.Embedding.refl τ` | Entire \(F(y)+u1\), every original derivative list, `lineCost` divided by \(1+u\) | `BlockPack` in `Counter.background` |
| `Receipt.snaps` and `Receipt.priced_inverse` | Same physical Hessian, mass \(m/2\), weighted kernel amplitude \(4/m\), counting inverse bound \(4/m^2\) | `Before.full_pack` and the physical stationary branch |
| `Counter.background` and `Counter.service` | Same selected forest, paths, choices, complete joint pair and actual stationary graph | Full Taylor/logarithm service described by the earlier analytic producer |

The new calculations close the exponential counting and weighted
coercivity inputs which the stationary-branch unit explicitly imported.
They also identify exactly why the scalar shift has no perturbation cost
and why every paid inverse derivative keeps one \(1+u\) denominator.
The following boundaries remain explicit.

1. **Native whole-space identities.** The source's sup-row and counting
   Schur inequalities, positive-definite determinant criterion, and
   conversion from the complete inverse estimate to every native kernel
   read retain their original finite-dimensional implementations.
   The proofs were inspected where recorded, but this note does not
   reconstruct them through component fields. The same applies to the
   complete `paint`/`tint`/`entry`/`block_congr` realization.
2. **Earlier lattice geometry.** The cover box and halo image bound are
   used with the original separation/lift/wrap facts. This note does not
   reprove the underlying finite-torus metric construction.
3. **The supplied physical Hessian.** The full physical `PathData.Bounds`,
   gauge analytic purchases, forest geometry, flat Hessian gap and
   `paid_ball` bounds remain those of the earlier stationary unit.
   Neither weighted-inverse theorem creates those hypotheses.
4. **Higher tensor multiplication and stationary composition.**
   `Cable.multiply`, its finite ordered partitions and compact
   `unitTwo` supplier, and `Cable.attach` with the actual stationary
   envelopes are retained at their exact interfaces. This note checks
   the inverse recurrence and shift dependence; it does not claim a new
   reconstruction of the complete partition calculus or of the
   logarithmic tensor producer.
5. **Iteration.** These are real-domain, finite-order estimates on each
   actual period. They do not by themselves establish the later common
   complex widths, repeated-step summability, scale induction, or final
   continuum limits.

The accompanying
`weighted_inverse_producer_source_registry.json` records the exact
literal declarations, original line numbers, pinned whole-file hashes,
and selected supplying relationships. Its
`weighted_inverse_producer_registry_check.json` checks file identity,
exact declaration tokens, original-archive equality and reference
endpoints. The author receipt passes 26 files, 229 selected declarations,
26 original-archive comparisons and 141 selected supplying relationships: 97
definitions or contracts, 97 inspected proof bodies and 35 retained
suppliers. It neither runs Lean nor verifies semantic dependencies or
the mathematical proof. Reading a recorded proof body and reproducing
the bounded calculation above are distinct from a complete formal
replay.

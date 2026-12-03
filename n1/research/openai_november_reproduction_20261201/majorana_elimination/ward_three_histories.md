# Three physical histories can reverse a Ward sign that every two-history mixture preserves

Wilson–Majorana B08, [Issue 107][issue]. Human operator Li Botao, OpenAI Codex. Input [aaaa4ed0][input]. Use the original gauge history under every mark as in the November [QCD calibration][qcd] and [chiral marked reading][chiral]. All independent draws below use one common probability law, including its diagonal pairs. Use the oriented undivided rows with a positive gauge reference, or include the Pfaffian sign with each divided row under an absolute reference. The measured fields below have positive orientation. The parameter varied in the field example is a history weight; its sea and valence mass are fixed.

## Extremal laws for an original mass contrast

Let $c,\tau,s$ be the two-component real mass, mixing and supercurrent rows of a history in the [projected Wilson normalization][rows]. Bars denote their means under a probability law on the chosen histories. With $\widehat\delta=\det(\bar c,\bar\tau)$ and $P=\det(\bar\tau,\bar s)$, the contrast at a real trial mass ratio $\mu$ is
$$
 P-\mu\widehat\delta=\det(\bar\tau,\bar s+\mu\bar c).
$$
On a finite collection of histories with $k$ extra affine moment constraints, each extremum of this contrast is attained on at most $k+3$ histories. For the denominator alone use columns $c,\tau$. Zero weights are allowed.

Indeed, choose an extremizing law of minimum support. With $h$ positive weights, its two-sided feasible weight variations have dimension at least $h-k-1$. The first variation of the contrast is zero on that space. The second-order term is the determinant of the variation of a real two-by-two matrix. The form $ad-bc$ has two positive and two negative squares, by writing each product as a difference of two squares. A semidefinite restriction on a space of dimension greater than two must therefore have a nonzero null direction, including the case in which the map to matrices has a kernel. At an extremum the tangent restriction is semidefinite. Moving in a null direction preserves the exact quadratic all the way to the first vanishing weight. This contradicts minimal support if $h>k+3$.

For a regular ratio $\mu=P/\widehat\delta$ choose the unit vector $e$ in the direction of $\bar\tau$ and its counterclockwise perpendicular $n$. Impose two affine moment constraints
$$
 \mathbb E(n\cdot\tau)=\mathbb E[n\cdot(s+\mu c)]=0 .
$$
On this slice the contrast vanishes and $\widehat\delta=-\mathbb E(e\cdot\tau)\mathbb E(n\cdot c)$. Maximize the product with the sign giving the original denominator orientation. This quadratic has only one positive and one negative square before restriction. The same argument gives a law on at most $k+4$ histories with the original mass ratio, the same denominator sign and at least its original magnitude. On a compact continuous history space with continuous marks and constraints, first apply finite-dimensional Carathéodory to their combined moment vector. Undivided continuous cofactors may be used in the positive Haar reference. Claims about unbounded divided rows require their own attainment argument.

Four histories can be necessary even without extra constraints. Assign $(a,x,z)$ the values $(1/2,0,0),(0,1/2,0),(0,0,1/2),(-1/2,-1/2,-1/2)$, and use $\tau=(1+a,x)$, $c=(-x,a-1)$, $s=(0,z)$. At their barycentric mean the denominator is $1-a^2-x^2$ and the numerator is $(1+a)z$. Ratio zero with denominator at least one forces $a=x=z=0$, uniquely the four equal weights.

## A physical triangle at period 36

Fix $m=-1/2592$, $\beta=4\log36$, clock $t=12$. Use three distinct cold-start histories from the [signed lower-cap archive][data]. Each history has all original current contractions, with the four-origin prescription. The SHA-256 digests identify the fields.

| Chain | Trajectory | Field SHA-256 |
|---:|---:|---|
| 0 | 4 | `3ddbce40983bdca0b92c1f5e3a7919736ae42447fc28173b0c39ec0b3243422e` |
| 2 | 8 | `78dc79e4175523c5eb06598808bef9ee23559b876e17a69014f8ffffa69068ed` |
| 4 | 16 | `538cdec1f52c583e48432dcf6fd6f1f899e039f952353ade40ad486c40b4c363` |

For **every probability law on any two** of these three fields, $10^{18}P>13325$. For weights $(15,12,5)/32$ on all three, $10^{18}P<-35239$. The enclosures include the original solver errors and arbitrary positive within-class reweighting in the [certified link neighborhoods][reweight]. The numerator has an interior negative minimum and positive values on the entire boundary. Its quadratic Hessian on the triangle must be positive definite: a flat minimum direction would meet the positive boundary. Consequently the entire zero level is an ellipse strictly inside the probability triangle.

On the chord with weights $(x,27/32-x,5/32)$ the two roots and their original denominators satisfy
$$
 \begin{aligned}
 148/1000<x<149/1000 &: & 10^{18}\widehat\delta&<-100714,\\
 787/1000<x<789/1000 &: & 10^{18}\widehat\delta&<-720092 .
 \end{aligned}
$$
The outward endpoint enclosures have opposite numerator signs on each interval. For $\widehat\delta$ the two endpoint values and their symmetrized mixed coefficient enclose the full quadratic on each segment. Both of these zeros give regular mass readings. The same ellipse also contains a common zero. The three signed planar areas of the pairs of mixing rows have the same strict sign. Divide them by their sum to get the positive weights where $\bar\tau=0$. In the order of the table their respective weights in thousandths lie in $[174,175],[543,545],[281,282]$. At that law both determinants vanish.

This common zero is transverse. At its exact weights the original rows satisfy
$$
 13739<10^{18}\det(\bar c,\bar s)<13964,\qquad
 -2583415<10^{18}\det(\tau_0-\tau_2,\tau_1-\tau_2)<-2583124 ,
$$
where the subscripts enumerate the three fields in table order. The second factor makes the two independent weight variations span the whole $d\bar\tau$ plane. At $\bar\tau=0$ the first variations are $dP=\det(d\bar\tau,\bar s)$ and $d\widehat\delta=\det(\bar c,d\bar\tau)$. The first factor makes these independent. The inverse function theorem puts an open disk about $(0,0)$ in the attainable $(P,\widehat\delta)$ plane. For **every real $\mu$ and either denominator sign**, choose a sufficiently small nonzero $y$ of that sign. The disk contains $(\mu y,y)$ and hence a regular reading $P/\widehat\delta=\mu$. The bare mass remains fixed in this argument.

In fact the attainable pair $(10^{18}P,10^{18}\widehat\delta)$ contains the closed square $[-72,72]^2$. Start from the exact weights at $\bar\tau=0$ and add
$$
 10^{-9}\begin{pmatrix}52832&-10858\\-68626&13575\\15794&-2717\end{pmatrix}
 \binom{x}{y},\qquad |x|,|y|\le128.
$$
Both columns sum to zero and each displacement is smaller than the least initial weight. In these coordinates the determinant pair is exactly linear plus quadratic. The [outward rational calculation](check_ward_three_histories.py) bounds the difference from $(x,y)$ by $55747/1000$ and $54267/1000$ in the respective components. It expands each determinant with the perturbed rows in both slots and includes the link-tube error. For any target in the stated square, subtract the difference from the target. This continuous map takes the entire closed coordinate square into itself since $72+55747/1000<128$. Its Brouwer fixed point realizes the target. In particular each real ratio $\mu$ is attained with either denominator sign and $10^{18}|\widehat\delta|=72/\max(1,|\mu|)$.

The local open-image conclusion also allows a strictly positive smooth gauge reweighting on the entire finite lattice. Choose fixed smooth bumps on the three certified open tubes and normalize each to signed integral one. Their entire support has positive physical Pfaffian. Adding a small positive constant to their convex combination includes the original signed law with a small fixed weight after normalization. The resulting six row means and their weight derivatives depend smoothly on that weight. The implicit function theorem continues the transverse common zero inside the triangle and keeps the image locally open. Gauge averaging the bumps preserves the gauge-invariant rows. Such reweightings change the gauge law. The original Wilson Gibbs weight fixes one reading, whose integrated lower-endpoint sign remains open.

## Replay

The [exact program](check_ward_three_histories.py) encloses the maximum and minimum of both determinants over every distribution on each archived pool of 64, 6 and 8 individually weighted checkpoints at periods 36, 42 and 48. For each triangle it tests vertices, stationary edge values and any interior definite stationary point. A singular stationary quadratic on a triangle takes its stationary value also on the boundary. Entrywise interval endpoints bound each triangle because its barycentric weights are nonnegative. The support theorem applies to the true determinant before these interval enclosures.

Run `python3 -IB check_ward_three_histories.py`. Independent internal OpenAI Codex reviewer `scope_review` checked the support counts, supplied the four-history sharpness fixture, and independently recovered the bounds and transverse common zero from the twelve original source readings.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/aaaa4ed007ec19c0a1037c5d49376451992951a4
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[rows]: rhmc_ward_first_batches.md
[data]: rhmc_ward_start_mixtures.md
[reweight]: ward_weight_sign.md

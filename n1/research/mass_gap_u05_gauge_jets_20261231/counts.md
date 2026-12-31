# Isolating an index count

Write $X_{ij}$ for the sum of replacements $i\mapsto j$,
$N_i=X_{ii}$ for the count, and $H_i$ for the operator from the
quadratic variation. [`Operators`](Operators.lean#L27) lists the needed identities.
The instance [`operators`](Exactness.lean#L26) is constructed for the actual labels.

## Algebra on labels

Using $[A,B]=AB-BA$, the basic relations are
$$
 [X_{ij},D_k]=[k=i]D_j,\qquad
 [H_i,D_k]=[k=i]N_i,\qquad [H_i,N_i]=H_i ,
$$
$$
 [X_{ij},X_{kl}]=[i=l]X_{kj}-[k=j]X_{il}.
$$
See [`slide_total`](Brackets.lean#L66), [`bend_total`](Brackets.lean#L81), [`jet_induction`](Brackets.lean#L96),
[`bend_slide`](Brackets.lean#L139) and [`slide_slide`](Brackets.lean#L151) on raw inputs and
[`X_comm`](Action.lean#L115), [`H_comm`](Action.lean#L127), [`H_diagonal`](Action.lean#L141) and [`X_cross`](Action.lean#L148) after
descent. In particular the four $N_i$ commute.

On a raw word $N_i$ is multiplication by [`tally`](Weights.lean#L180), the number
of $i$ slots. [`tally_eigen`](Weights.lean#L231) and [`tally_le`](Weights.lean#L210) put this integer
between 0 and the engineering weight. Thus on words of weight at
most $n$ the polynomial
$$
 \prod_{k=1}^{n+1}\left(1-\frac{1+N_i}{k}\right)
$$
vanishes. [`sift_slide`](Weights.lean#L247) and [`sift_X_rep`](Action.lean#L188) transfer the vanishing
to the quotient. If $(N_i+c)V=0$ with real $c>0$, the factors on
$V$ would be $(k-1+c)/k$, all nonzero. Hence $V=0$ by
[`sift_negative`](Weights.lean#L261) and [`X_positive`](Action.lean#L197). This argument requires no
choice of a basis of eigenvectors downstairs.

## A subspace of available columns

For $I$ a set of directions let
$$
 W(I,n)=E_{n-1}+\sum_{k\in I}D_k E_{n-2}.
$$
All level subtractions truncate at zero. The very low levels
vanish. [`allowed`](Operators.lean#L47), [`allowed_le`](Operators.lean#L62) and [`allowed_finite`](Operators.lean#L71) define
this finite-dimensional space inside $E_n$.
[`D_allowed`](Operators.lean#L74) sends it two levels up. For $i\notin I$,
[`Operators.X_allowed`](Operators.lean#L93) and [`Operators.H_allowed`](Operators.lean#L106) preserve the
list $I$, with $H_i$ lowering the level by two. Therefore
$N_i+c$ maps $W(I,n)$ onto itself for $c>0$, since its restriction
is injective. [`back`](Operators.lean#L119) and [`Operators.cancel`](Operators.lean#L132) allow the inference
$$
 (N_i+c)V\in W(I,n)\quad\Longrightarrow\quad V\in W(I,n).
$$

## Eliminating the count of the chosen direction

Suppose $V\in E_n$, $i\notin I$ and $D_i V\in W(I,n+2)$.
Our conclusion will be $N_i V\in W(I,n)$. A single application
of $H_i$ leaves the unwanted term $D_i H_i V$. Instead use
[`Operators.exchange`](Diagonal.lean#L52) for all $d\ge0$,
$$
 H_i^{d+1}D_i V
 =D_i H_i^{d+1}V+(d+1)(N_i+d/2)H_i^d V.
$$
Start at large $d$, where [`Operators.fall_level`](Diagonal.lean#L36) gives zero.
If $H_i^{d+1} V\in W(I,n-2(d+1))$, the first term on the right
lies in $W(I,n-2d)$, with the low-level cases checked separately.
The left side lies there by [`Operators.fall_allowed`](Diagonal.lean#L44). This
proves [`Operators.shifted`](Diagonal.lean#L67). For $d>0$ cancellation proves
[`Operators.recover_fall`](Diagonal.lean#L82) by descent. At $d=0$ it gives exactly
[`Operators.diagonal`](Diagonal.lean#L100). There is no division by $N_i$.

## A second direction

Take $j\notin I$, $j\ne i$. The operator $X_{ji}$ commutes with
$D_i$ and preserves the available columns. Apply the preceding
result to $X_{ji}V$, then subtract $X_{ji}N_i V$.
By [`X_up`](Action.lean#L165) the difference is $X_{ji}V$, so it belongs to
$W(I,n)$ by [`Operators.raise_mem`](Diagonal.lean#L111). In the reverse direction
$(N_i+1)X_{ij}V=X_{ij}N_i V$ by [`X_down`](Action.lean#L170). Cancellation gives
[`Operators.lower_mem`](Diagonal.lean#L121). Finally [`X_switch`](Action.lean#L175) yields
$$
 (N_j-N_i)V=(X_{ij}X_{ji}-X_{ji}X_{ij})V\in W(I,n).
$$
Adding back $N_i V$ proves [`Operators.shear`](Diagonal.lean#L129), which includes
$j=i$ as well. This is the step that lets us remove further
columns without restoring ones already removed.

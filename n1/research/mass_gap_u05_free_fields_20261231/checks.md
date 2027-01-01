# Exact examples and failure modes

Run `python3 -I -B -Werror check_panels.py` in this directory.
The [program](check_panels.py) uses integer and rational arithmetic.
Its inputs are finite algebra examples. No gauge or Grassmann
integral is approximated by these examples.

## Repeated derivatives and ordered slots

For nondecreasing profiles of length zero through seven over the
four directions, enumerate the correct number $\binom{k+3}{3}$.
For every axis verify that inserting the shifted direction is
injective, agrees with sorting, and commutes with insertion of
each other shifted direction. These exercise the cyclic convention
of [`more`](Independence.lean#L53), including repeated copies of one direction.

An ordered example uses two noncommuting integer matrices. A slot
is multiplied by the derivatives of its test monomial at
$(2,2,2,2)$, with a minus sign per derivative. Read the ordered
product by the linear functional $M_{01}-2 M_{10}$. For every
word of lengths one to five, test every slot on every axis.
Adding a derivative at that slot has exactly the effect of
moving it to the test with a minus sign. Rotating the word to
put this slot first changes the value in 622 of the 1,032
comparisons. Thus the test is sensitive to the order in
[`slot_der`](Responses.lean#L103). It does not model anticommutation.

## Arrays with two independent tail coordinates

For a row $(a,b)$ interpret its value at $x$ as $a x-b$.
Two rows form one array by taking the first row on even $i$
and the second on odd $i$, independently of $N$. Each such
array is Tiny exactly when both residuals are zero. One can
add terms dominated by $1/(N+1)$ without affecting the
quotient. In particular the arrays in this example need
not themselves have limits.

The exact solver compares rational ranks with and without
the target column. A nonzero rational pivot stays nonzero
over $\mathbb C$. It compares solvability of the entire
system to solvability of all subsets of at most $b+1$ probes
in dimension $b$. It can stop at the first inconsistent
subset. For dimensions zero through eight it also constructs
a minimally inconsistent family of size $b+1$. Multiply the
rows of the example in [the measurement note](panels.md) by
two different nonzero weights on the even and odd subsequences.
Deleting any one equation admits a solution. This includes
the empty vector space with a failed constant equation.

In separate tests a response fitted to one component need
not fit the other, and a fit to every probe on its own need
not be a joint fit. Finally the mask example checks all
$3^4$ assignments of three possible baselines to four empty
masks. Comparing pairs fixes one common scalar. Checking just
one empty mask at a time need not do this.

## Recorded result

The deterministic run passed 8,037 checks. It included 180
generated systems of vector equations, 90 with planted solutions,
and 5,280 two-direction comparisons. The SHA-256 digest of
the ordered observations was
`9e4b4eae0a21b116e64eb8514e6308a5bff75637267456260c60a9730f3974d9`.

The universal statements are proved separately in [Lean](Result.lean).
The examples do not establish the interacting estimates in
[the lattice application](lattice.md).

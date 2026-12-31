# Errors and mixed pairings

## Scales

[The logarithmic ratio](SrpRatio.lean) includes eventual equality
`x = x₀ + c log(a/r)` with positive `a,c`. Under this schedule,
`P^C e` and `P^C r^δ` tend to zero for every real `C` and every
positive `δ`. In the first [exponent comparison](SrpError.lean)
the negative fourth power dominates the cubic. In the
[second](SrpScale.lean) the linear term in `x` dominates.

For each column entry of degree `d` the hypothesis is an eventual
bound by `B P^C r^(d−ε)` for each positive `ε`. To obtain a given
power test, [spend half the exponent](SrbSize.lean) in this bound.
The remaining half absorbs the factor `P^C`. Each comparison has
its own eventual bound. We first fix the probes and the integer
increment, then [take the scale limit](SrbError.lean).

## Determinants

For a finite tuple in an inner product space a vector of coefficients
in the kernel of the Gram matrix produces a linear combination
orthogonal to the whole tuple, hence to itself. The converse follows
by taking inner products. This is the [determinant
test](SrgGram.lean) used here. Continuity in the entries gives
[eventual independence](SrgEnd.lean).

The mixed probes can have distinct labels and distinct compact
positive-time tests. No zero-integral condition occurs in this
argument. [Evaluate their reflected pairs](SrsPair.lean) at scale
`r`. The result is independent of the reconstruction space, so
the cutoff obtained from determinant continuity works for all
spaces at once. For arbitrary sizes, [construct a space](SrkEnd.lean)
and contradict each proposed finite dimension by using one more
independent vector.

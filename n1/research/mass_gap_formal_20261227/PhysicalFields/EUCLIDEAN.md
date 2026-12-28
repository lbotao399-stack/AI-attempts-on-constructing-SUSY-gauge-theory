# Rotation measurements on a fixed Euclidean annulus

[Statement](README.md) · [Two insertions](SHELL.md) · [Verification](REPLAY.md)

The [general theorem](LocalBounds/EuclideanGap.lean#L24) and its [compact-test version](LocalBounds/EuclideanGap.lean#L63) now use smooth shapes supported on the annulus $1\leq\|z\|\leq 2$ in $\mathbb C^2$ with its product norm. The reference is [Xu v2](https://arxiv.org/abs/2612.20720v2), Appendices B.1 and B.3. The tests shrink to the center along $r_n=2^{-n}$.

## Why a pointwise remainder suffices

Write $D_i$ for each coordinate derivative in the frame $z,y$ with $y=(-\bar z_2,\bar z_1)$. The [coordinate rules](LocalBounds/EuclideanFrame.lean) give $D_i x_j=\delta_{ij}$ and commuting derivatives. A derivative of $f(x/r_n)$ costs a factor $1/r_n$. Multiplying an uncontrolled $o(1)$ error by this factor could destroy convergence.

For $j\ne i$, the [cutoff identity](LocalBounds/EuclideanRegular.lean#L66) gives

$$
D_i f = D_j(x_j D_i f) - D_i(x_j D_j f).
$$

Each term in parentheses scales as a fixed annular shape. A coordinate supplies the factor $r_n$ that cancels the cost of differentiation. [Integration by parts](LocalBounds/EuclideanParts.lean) moves further derivatives onto the fields. The [restricted test space](LocalBounds/EuclideanRestriction.lean) remains closed under differentiation and multiplication by a coordinate. The [Wilson estimate](LocalBounds/EuclideanWilson.lean) therefore uses only $o(1)$ for fixed shapes and a fixed spectator.

## What still has to be supplied

The [ray hypotheses](LocalBounds/EuclideanLines.lean#L45) take separated two-insertion readings with the integration by parts identities, the signed Ward identity and the stress rotation law with a nonzero normalization. For each shape and pair of fields the finite Wilson list is fixed independently of the radius and spectator. The threshold for an error tolerance may depend on the spectator. [EuclideanFlux](LocalBounds/EuclideanFlux.lean) identifies the four stress contractions at each radius.

This construction supplies the shell test space. The physical readings and their laws, the scalar local relation, angular and mean data and the energy-band measurements remain hypotheses. The result leaves H1 and U1 open.

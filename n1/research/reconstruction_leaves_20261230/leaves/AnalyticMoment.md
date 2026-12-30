# `AnalyticMoment`

A holomorphic function that is bounded by `e^{MV}` on a disk and is at least `e^{-AV}` at one point near the centre is rarely much smaller than `e^{-V}` on the real axis,
uniformly in `V`. Proved: `Recon.analyticMoment` (`Recon/Proof/AnalyticMoment.lean`).

It is split in `Recon/Stmt/Moment.lean`, composed in `Recon/Compose/Moment.lean`. The zeros in a smaller disk are taken out one by one with Blaschke factors, and their number is
at most a multiple of `V` (`ExtractZero`, `Factorization`). The rest has no zeros and is bounded from below by the inequality of Harnack (`Harnack`). The product over the zeros has
a finite moment by the inequality of the means (`ZeroMoment`).

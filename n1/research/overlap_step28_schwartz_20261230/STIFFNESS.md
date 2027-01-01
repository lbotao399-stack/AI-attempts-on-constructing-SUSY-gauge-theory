# Averaging the constrained Hessian

[Reference law](WALL.md) · [Localized impulses](LOCALRESPONSE.md) · [Verification](VERIFY.md)

In the full real chart set \(\mathcal E=\beta S_W-\sum_{e\ {\rm free}}
\log\cos X_{e,1}\). The reference law integrates on the free cube,
at \(X=Eu\). In this note \(H\) denotes the ordinary second derivative.
Take any two full directions \(Y,Z\) bounded componentwise by
\(Kq^{d(x,\cdot)}\) and \(Kq^{d(y,\cdot)}\), with the uniform
response constants from `LocalResponse.Core`.
[`BoxLaw.Region.stiff_bound`](ChargeLimit/BrickStiff.lean) proves
\[
  \left|\mathbb E H_{\mathcal E}(Eu)[Y,Z]
       -\beta H_{S_W}(0)[Y,Z]\right|\le C p^{d(x,y)}.
\]
Here \(0<p<1\) and \(C\) are independent of \(N,\beta\ge1\) and of
the chosen radius in the admissible window. This is the expectation
term of the differentiated free energy. The covariance term must be
estimated separately.

* [`Region.face`](ChargeLimit/BrickSquare.lean) bounds the second
  moment of the sup norm of the twelve readings on each face by
  \(12288/\beta\). Reserved coordinates contribute zero.
* [The Hessian of a single plaquette](ChargeLimit/BrickFace.lean)
  has a quadratic Taylor remainder after subtracting its first variation.
  Compactness is used only in this fixed twelve-dimensional step.
  [`Region.change`](ChargeLimit/BrickCenter.lean) integrates the linear
  term to zero exactly. The quadratic remainder cancels the external
  factor of \(\beta\).
* [`Rate.faces`](ChargeLimit/BrickSum.lean) sums the local errors before
  removing the separation weight. [`Rate.volume`](ChargeLimit/BrickVolume.lean)
  treats the Haar correction with \(\sec^2\le4\).
* [`Rate.slow` and `Rate.damp`](ChargeLimit/BrickSlow.lean)
  verify the reciprocal test weights
  \(W_i=p^{d(y,i)}/p^{d(x,i)}\) for the same \(p\).
  The [choice](ChargeLimit/BrickRate.lean) allows \(q\le p^4\)
  and the required nearest-neighbor tolerance simultaneously.

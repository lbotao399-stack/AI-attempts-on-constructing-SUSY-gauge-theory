# D05 positive-mass-only thermal port criterion

Partial native-fiber criterion. It does not require a massless neutral inverse, an inverse-third moment, or a mass Taylor expansion for the rough exterior.

Fix the finite patch with the uniformly conditioned free-exterior reference Fredholm matrix \(K_{\rm ref,0}\), whose complex nullity is four. Keep a genuine fixed original exterior, and select two admissible completions, neutral candidate and charged candidate, differing only in the finite patch support \(S\). Set \(D_n,D_c\) to their actual overlap operators and \(\chi=e^{-a d(\cdot,S)}\). Suppose that in a common local gauge their links on a fixed large buffer of radius \(L\) agree with the corresponding reference links up to \(\epsilon\), and that both true Wilson endpoints have a common gap; no control outside that buffer is needed in the estimates below. At \(m=N^{-2}\), the required extra input is the localized **positive-mass** inverse-square bound at the neutral completion
\[
 \|\chi D_{n,m}^{-1}\|_{\rm HS}\le M
\]
for a fixed \(M\).

**Localized Green anchor from one moment.** Let \(G_{f,m}=D_{{\rm free},m}^{-1}\) and \(F=\eta G_{f,m}\chi\), where \(\eta=1\) near the core and cuts off in the inner part of the buffer. The free massive kernel obeys \(C(1+d)^{-3}\) at \(m=N^{-2}\) and the same \(\ell^2\) column tail \(O(L^{-1})\). One proof is the free Fourier shell argument; alternatively the free massless Green convolution estimate and a small \(mN\) Neumann series preserve this kernel bound. Free AP inverse-square has uniformly bounded site diagonal. Compute the actual residual
\[
 D_{n,m}F-\chi=(D_{n,m}-D_{{\rm free},m})F+
 [D_{{\rm free},m},\eta]G_{f,m}\chi+(\eta-1)\chi.
\]
The first term has Hilbert–Schmidt norm \(O(\epsilon+e^{-cL})\), since the uniformly gapped sign-resolvent comparison on vectors supported in the inside half-buffer gives that operator norm bound and \(\|F\|_{\rm HS}=O(1)\). For the second, the overlap exponential kernel gives commutator norm \(O(1/L)\); applied to the shell part of \(G_{f,m}\chi\) its Hilbert–Schmidt input is \(O(1/L)\) by the distant column tail and the localized \(\chi\); the well-inside and well-outside input parts contribute exponential tails because crossing the commutator's transition requires a jump of order \(L\). The last term also has exponential tail. Thus the residual is \(O(\epsilon+L^{-2})\) in Hilbert–Schmidt norm. Multiplying on the left by \(\chi D_{n,m}^{-1}\) and using the assumed moment yields
\[
 \|\chi D_{n,m}^{-1}\chi-\chi G_{f,m}\chi\|_1
 \le C(M+1)(\epsilon+L^{-2}).
\]
Here the extra cutoff removal costs an exponentially small trace norm by two Hilbert–Schmidt factors. The free \(m\)-to-zero weighted Green difference is \(O(m)\). This argument estimates the anchor at the *physical positive mass itself*.

**Exact four-slot lower bound.** The anchored difference \(D_c-D_n=\chi B\chi\) has \(\|B-B_{\rm ref}\|\le C(\epsilon+e^{-cL})\) by the weighted sign-resolvent endpoint comparison (the Wilson differences are supported in \(S\)). Thus \(K_m=I+(1-m)\chi D_{n,m}^{-1}\chi B\) is close to \(K_{\rm ref,0}\) in norm, and \(\|K_m-I\|_1\) is bounded. Choose \(L\) large and then \(\epsilon\) small relative to \(M\) and the reference hard floor. All but the four smallest singular values of \(K_m\) retain a uniform floor; their product stays uniformly bounded below because the absolute deviations from one have bounded sum by the trace-norm singular value inequality. For the remaining four use exact Woodbury,
\[
 K_m^{-1}=I-(1-m)\chi D_{c,m}^{-1}\chi B .
\]
Its norm is \(O(1/m)\) by the actual physical mass floor. Consequently every one of the four costs **at most** a factor of order \(m\) in a lower determinant bound, so \(|\operatorname{Pf}(CD_{c,m})|/|\operatorname{Pf}(CD_{n,m})|\ge c m^2\). This lower bound does not identify the actual charged index or imply a matching upper bound; a separate relative-index transplant and positive kernel profile are needed for a Ward witness.

On any fixed positive-volume charged completion cap satisfying these hypotheses with uniform collar margins, this pays a lower conditional cap weight \(\gtrsim m^2 e^{-C\beta}\) relative to the full fiber, by the anchored determinant upper for all admissible completions using the same bounded neutral weighted massive Green. The missing input is **native prevalence on actual chosen neutral completions** of the local positive-mass inverse-square moment and suitable annuli, plus enough separated zero-mode profile weight. A cutoff-uniform total weighted microscopic count would control the site-averaged moment by translation invariance for configurations sampled directly from that massive law; transfer to the selected completion, or other proof of the moment there, is not automatic.

# Sharp scale barrier for the transmitted-volume architecture

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

## 1. What is being optimized

Keep the original massless vacuum, physical Majorana source, reflected
overlap inverse, and all contacts of [transmitted volume (1)--(7)]
(overlap_transmitted_volume_dec22.md).  Put

$$u_0=\sqrt{\log\beta/\beta}.$$

Allow the regularization threshold $0<\tau<1$, the integer end depth
$d\ge2$, and the exponential-conjugation rate $\alpha$ to vary.  The
resolvent perturbation requires $\alpha\le c\tau$.  Constants are
irrelevant in this scale statement, so write $h=\tau d$ for the largest
available conjugation exponent.  The existing proof has three separate
nonnegative losses per spatial area:

$$
       \frac1{\tau d},\qquad \tau^3,\qquad d u_0^4.                 \tag{1}
$$

The first is the rank discarded from the inverse join with logarithmic
budget of order one at cutoff $e^h$.  The second is the transmitted
regularization cost: its band trace is $d\tau^4$ and division by
$h\le C\tau d$ leaves $\tau^3$.  The third is the entire low space on an
end interval, because the proved fourth-moment count contains the floor
$d u_0^4$.  These are exactly the three terms used in the proof of
[volume sewing (1)--(4)](overlap_volume_sewing_dec22.md); none is a new
physical hypothesis.

## 2. Exact minimax theorem

For every $u\in(0,1)$ and all positive $\tau,d$,

$$
 \boxed{\displaystyle
 \max\left\{\frac1{\tau d},\tau^3,d u^4\right\}\ge u^{12/7}.}       \tag{2}
$$

Indeed the maximum is at least the weighted geometric mean with weights
$3/7,1/7,3/7$ in the displayed order:

$$
 \left(\frac1{\tau d}\right)^{3/7}
 (\tau^3)^{1/7}(d u^4)^{3/7}=u^{12/7}.                              \tag{3}
$$

Equality holds in the continuous problem at

$$
            \tau=u^{4/7},\qquad d=u^{-16/7}.                        \tag{4}
$$

Rounding $d$ upward changes only an absolute factor.  Thus the choices
$\tau=u_0^{4/7}$ and $d=\lceil\tau^{-4}\rceil$ in transmitted volume
are not merely convenient: they are the unique scale equalizer of all
three proved losses.  Retuning the strip cannot improve the
$A u_0^{12/7}=A(\log\beta/\beta)^{6/7}$ common loss.

## 3. Logical sharpness of the three inputs

This is an architecture statement, not a lower bound for the physical
gauge integral.  Each term in (1) is nevertheless individually sharp
given only the inputs currently used:

* A positive logarithmic budget of order $A$ permits $A/h$ singular
  values equal to $e^{-h}$, so the join discard cannot be smaller than
  $A/(\tau d)$ by a log-budget argument alone.
* A band log budget of order $A d\tau^4$ permits that budget to be
  concentrated in $A d\tau^4/h=A\tau^3$ contracting slots.  This is the
  charged-sector saturation test.
* The fourth-moment estimate permits $A d u_0^4$ arbitrarily small
  eigenvalue slots.  Their locations and multiplicities may realize an
  accidental kernel or a thermal resonance; the count alone cannot
  delete them.

The finite checker constructs these three abstract singular lists and
replays (2)--(4).  It does not assert that every list is realized by a
gauge field.  Consequently (2) identifies the exact information that
must be strengthened without turning a logical adversary into a
physical counterexample.

## 4. Consequences for perturbative and chiral improvements

Suppose a bounded-remainder one- or two-loop estimate, or a chiral
identity before blocking, improves the low-space floor from $u_0^4$ to
some number $z_N$.  The same calculation gives

$$
 \inf_{\tau,d>0}\max\left\{\frac1{\tau d},\tau^3,dz_N\right\}
       =z_N^{3/7}.                                                   \tag{5}
$$

Therefore a bounded total loss at area $A=N^3$ needs

$$
                         z_N\le C N^{-7}.                           \tag{6}
$$

Every fixed power of $\beta^{-1}$, including the translated
$\beta^{-3/50}$ gain, remains a power of $\log N$ on
$\beta/\log N$ in a compact positive interval and cannot imply (6).
Even if that gain multiplies the present floor, (5) gives exactly

$$
 A\left[u_0^4\beta^{-3/50}\right]^{3/7}
 =A(\log\beta)^{6/7}\beta^{-309/350},                               \tag{7}
$$

which still diverges in PR #725's prescribed regime where
$\beta/\log N$ stays in a fixed compact positive interval.  If the gain
multiplies the final loss instead, the conclusion is unchanged.

Thus finite-loop anomalous dimensions can assist trajectory matching,
but a finite perturbative power cannot by itself close unrestricted
normalization through this architecture.  A useful chiral input must do
one of the following stronger things before blocking: cancel the join
loss rather than estimate it, give source-weighted level repulsion of
order $N^{-7}$ at the low quartet, or correlate the three lists so their
worst cases cannot occur on the same physical fiber.  The last option is
precisely where the one-power variance and discarded-mean prediction
inequalities could add information not present in (1).

## 5. Scope

No score change is proposed.  Equations (2)--(7) neither disprove a
uniform terminal gap nor give the missing one-sided displacement bound.
They prove that the newly obtained exponent $6/7$ is optimal under the
three presently proved strip inputs and turn the remaining obstruction
into a quantitative target.  The complete physical sources, vacuum
units, image multiplicities, kernels and charged saturation are retained.
This is a sharpness audit of merged PR #725's three transmitted-volume
losses, not a new transmission bound.  It imports no straight-grid or
Haar-prediction result from PR #724, combines neither route, and pools no
topology component, source sector, image multiplicity or research route.

Signed by OpenAI Codex GPT-6 /root under Li Botao.


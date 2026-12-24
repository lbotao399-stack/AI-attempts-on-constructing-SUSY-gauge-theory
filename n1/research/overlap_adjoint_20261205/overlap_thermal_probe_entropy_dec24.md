# Stopping the entropy sum when two buffers fit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original law (1)](overlap_thermal_probe_target_dec24.md)
and [two buffers (1)](overlap_thermal_probe_bridge_dec24.md) at
**fd2238239f15198d46a76d0214c9b060bc55beec**.
In particular $e^{-B\beta}\le m\le e^{-b_0\beta}$,
$B>b_0>0$, $\beta/\log N$ lies in a fixed compact positive interval,
$V=N^4$, $\ell=1+\log\beta$ and $s=\ell^{33}\beta^{-3/2}$.

For $L=\lceil\beta\ell^2\rceil$ take an interval of $L$ or $L+1$
slices in any axis. Write $X$ for all its internal axial links
and the transverse links on its interior slices. As in
[conditional information §3](overlap_spatial_information_dec22.md),
$d_m(X)$ is the divergence of the conditional law of $X$
given **all** other links from the pure gauge conditional at
the same exterior, averaged under $\mathbb P_m$. At every start,
$$
 \boxed{\displaystyle
 \frac{d_m(X)}{N^3}\le C\left[
        Ls+\ell^4s^{3/4}+\ell^{53}\beta^{-21/16}\right]
              \le C'\ell^{35}\beta^{-1/2}.}                        \tag{1}
$$
The first term is the cost of the total divergence divided among
the intervals. This result uses the positive exponential mass
range and the upper bound on $\log N/\beta$.

## 1. Short separations

Denote the chosen length by $l$. Take the largest power of two
$M_0\le N/(8l)$ and the $M_0$ intervals starting at
$b+2li$ for $0\le i<M_0$, with arbitrary $b$ modulo $N$.
Split by residue of $i$ modulo $2^p$ as in
[interleaving (5)–(6)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**.
At a split into $X',Y'$ the complement $W$ includes all
links of every other group. Their incident plaquettes are
disjoint, so the pure conditional factors. Hence
$$
 d_m(X')+d_m(Y')=d_m(X'\cup Y')+I_m(X':Y'\mid W).
$$
The root costs at most $C Vs$ by the chain rule and
[corner pressure (1)](overlap_corner_pressure_dec19.md),
blob **c803fd944a22911d4191ad468db5e5b9b25425d4**.
Indeed apply Jensen to $\log(d\mathbb P_m/d\mathbb P_{\rm g})$
under $\mathbb P_m$ and use the second moment of the clip.

Use $d=\lceil C_1\beta^{23/16}\rceil$ of two buffers (1).
Stop at the **first** $p_*$ with $2^{p_*}l\ge10d$.
This takes at most $C\ell$ levels and $2^{p_*}<M_0$ eventually.
At levels $0\le p<p_*$ the two unions have separation at
least $D=2^p l$, including across the wrap. Put
$\omega=s^{1/4}$ in this paragraph only,
$r=\lceil C_2\ell/\omega\rceil$, $K=\lceil C_3 Vs\ell\rceil$.
Use [short entries and separation (2)–(4)](overlap_thermal_boxes_slabs_dec23.md),
blob **dadc6fd1cae20e66438d32f4b2e4da8651dd6cfd**,
to obtain
$$
 I_m(X':Y'\mid W)
       \le C\left[V(e^{-c\omega D}+e^{-c\beta^8})
                          +\log V+(r/D)\ell K\right].              \tag{2}
$$

Here are the mass and volume checks for that use. Only §§1–2
of the cited estimate are needed. Use the common trace event
of [moving gauge §1](overlap_thermal_rows_gauge_dec23.md),
blob **2decb415dbfb49fcade8038dcfcde7b4dcac35b5**,
with exception at most $\exp(-V\beta^{-1-1/440})$.
It gives $\operatorname{Tr} f(\Gamma D_m)\le CVs$ for the
filter $f(x)=\omega^6/(x^2+\omega^2)^3$. The product
restriction on the three local traces has this same
exception bound after increasing the constant.
For the omitted entries the determinant comparison uses
$m^{-1}\le e^{B\beta}$, $\lfloor D/200\rfloor/\beta\to\infty$.
The weight of the degree tail uses
$$
 Z_m/Z_{\rm g}\ge e^{-CV},\qquad
 \log(Z_{\max(m,\beta^{-1})}/Z_m)\le C V(\beta^{-2}+s)
$$
by corner pressure (1)–(2) and the free thermal bound.
Hence the integrated tail is at most $e^{-cK}Z_m/Z_{\rm g}$.
All $D$ here are polynomial in $\beta$, $\omega D/\ell\to\infty$
and $V$ grows at least exponentially in $\beta$.
In particular the exception times $V^2$ in the density
comparison is bounded. These are the required inputs in
place of the physical box bounds there. No large-distance
series or auxiliary degree is used.

After division by $N^3 M_0$, the root costs at most $C Ls$.
Use $2^p/M_0\le16D/N$ for (2) and sum. The exponential
terms and $\log V$ cost at most $C\beta^{-2}$ in all.
The remaining term costs
$$
        C\ell\,r\ell K/V\le C'\ell^4 s^{3/4}.
$$

## 2. One comparison per remaining interval

In a stopped group with arrays $X_i$, let $W$ now denote its
complete exterior and $\mu_i$ the pure conditional factors
there. They depend only on $W$. Write $X_{-i}$ for all other
arrays in the group. The chain rule gives
$$
 \begin{aligned}
 d_m(X_i)&=\mathbb E_m D_{\rm KL}
      (\mathbb P_m(X_i\mid W)\Vert\mu_i)+I_m(X_i:X_{-i}\mid W),\\
 \sum_{\substack{i\\\mathrm{group}}}\mathbb E_m D_{\rm KL}
      (\mathbb P_m(X_i\mid W)\Vert\mu_i)
             &\le d_m\left(\bigcup_{\substack{i\\\mathrm{group}}} X_i\right).
 \end{aligned}                                                       \tag{3}
$$
The difference on the second line is the conditional
divergence from the product of the group's own marginals.
In particular it has the sign needed here.

Starts in the group are separated by at least $20d$, and
the whole list fits in a quarter period. Enlarge the $l$
slices of $X_i$ by $d$ on each side to form $E_1$ and
adjoin two exterior length-$d$ buffers. The remaining
interval $E_2$ contains all of $X_{-i}$ with margin at
least $d/4$, and both intervals have at least $d$ slices.
Thus each information in (3) is at most
$C N^3\ell^{53}\beta^{-21/16}$ by two buffers (1), with
the same conditioning links $W$. Empty complements cost zero.
There are exactly $M_0$ individual comparisons over all
groups. Divide by $N^3 M_0$ and combine with §1.
Translation with the original spin seam restored makes
the answer independent of the start. This proves (1).

## 3. Free lines and tests

For the free parity lines $X_i$ in $L$ consecutive bond
starts let $W$ be all other links and $p=N^3/2$.
Condition on the other links in the length-$(L+1)$ interval
of (1) and drop their marginal divergence. For any fixed
order and the line rotations $R_i$, the conditional means
$M_i=\mathbb E_m(R_i\mid W,X_{<i})$ satisfy
$$
 \boxed{\displaystyle
 \frac1p\sum_{\substack{i\\\mathrm{lines}}}
               \mathbb E_m\|M_i\|_{\rm HS}^2
                    \le C\ell^{35}\beta^{-1/2}.}                   \tag{4}
$$
Use the product pure reference and Pinsker's inequality on
each of the nine entries as in [centered (2)](overlap_thermal_probe_centered_dec24.md).
The pure squared means cost $C(e^{-cL/\beta}+1/\beta)$.

For $q$ disjoint straight products as in moving gauge (2)
the variation from product Haar is at most
$C q^{3/2}\ell^{35/2}\beta^{-1/4}$ by that same translation
and marginal argument. For [one passage (1)](overlap_thermal_probe_passage_dec24.md)
at $t=m/\sqrt{1-m^2}$ the upper bound becomes
$C(1+q)\ell^{35/2}\beta^{-1/4}$. Indeed the Gaussian information
divided by $N^3$ costs at most $C\ell^{53}\beta^{-21/16}$ by
[response (1)](overlap_thermal_probe_response_dec24.md).
The chain rule and polynomial endpoint argument take the
square root of the combined cost. This last statement uses
$q$ in the sense of passage (1). Neither (4) nor its square
root summed over a number of levels proportional to $\beta$
gives a vanishing bound.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

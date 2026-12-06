# B08.5 — optimal third-order native pressure certificate

Use the exact original pressure tilt \(\nu_\mu=wP_\mu/Z_\mu\) of the 12:12 theorem. Put \(p=2k\), \(q_i=\mu^p/(s_i^p+\mu^p)\), take one \(s_i\) per skew pair, and conditionally on gauge history \(U\) let \(N\) be the sum of independent Bernoulli variables with probabilities \(q_i\). Then \(Z_0/Z_\mu\ge\Pr(N=0)\), and \(\mathbb E\binom Nj=\mathbb E_{\nu_\mu}e_j(q)=:m_j\). Keep the original measure and the complete marked reader weight.

For any integer \(a\ge2\), define
\[
 f_a(n)=\frac{(1-n)(n-a)(n-a-1)}{a(a+1)}.
\]
Then \(f_a(0)=1\) and \(f_a(n)\le0\) on every positive integer: the only potentially positive interval between the last roots contains no integer. Therefore
\[
 \frac{Z_0}{Z_\mu}\ge \max\!\left(0,\ \sup_{a\ge2}\!
    \left(1-m_1+\frac{(4a-2)m_2-6m_3}{a(a+1)}\right)\right).
\]
This includes the standard cubic Bonferroni bound at \(a=2\). Example: a synthetic two-history mixture has \(N=0\) with probability \(1/5\) and \(N=4\) otherwise. The standard cubic gives \(-3/5\); the new bound gives exact \(1/5\) at \(a=3\) or 4. This separation is robust to perturbing the q's away from 0 and 1. If \(m_2>0\), integer maximization only needs floor/ceiling (clipped to the chosen interval) of \((c+\sqrt{c(c+4)})/4\), \(c=2+6m_3/m_2\). This follows by differentiating \((4a-c)/(a(a+1))\). If \(m_2=0\), \(m_3=0\) and every \(a\) gives \(1-m_1\).

This bound is optimal within the class of polynomials of degree at most 3 that minorize \(1_{n=0}\) given support in \(\{0,\ldots,M\}\), \(M\ge3\). If the expectation of such a polynomial is positive, its value at zero is positive and can be increased to 1 by scaling without harming feasibility or the bound. The three remaining coefficients have the pointed feasible polyhedron cut out by \(f(n)\le0\), \(1\le n\le M\): no line can have zero evaluations on the first three distinct positive nodes unless it is identically zero, by the Vandermonde determinant and \(f(0)\) being fixed. The bounded objective attains a maximum at a vertex of this finite-dimensional polyhedron. A vertex requires three independent active inequalities and hence three distinct positive integer roots. The leading coefficient is negative since \(f(0)=1\). The first root must be 1 (otherwise \(f(1)>0\)) and the other two must be consecutive (otherwise \(f>0\) at a point between them). Thus all candidate vertices are the displayed family with \(2\le a\le M-1\); the zero polynomial accounts for the case no positive expectation. Taking the maximum conditionally on any fixed measurable original gauge coarse history and then averaging gives a potentially stronger certificate. The conditional moments must be computed in the same native tilt, not a surrogate law.

A separate, complementary criterion allows a hard count above one. Fix \(0<t<1\), set \(S(U)=\prod_{q_i>t}(1-q_i)^{1/p}\), \(H(U)=\sum_{q_i\le t}q_i\), and \(a_0=\mathbb E_\nu S\). When \(a_0>0\), \(\log(1-q)\ge-q/(1-t)\) for hard factors and Jensen in the native law tilted by \(S/a_0\) yield
\[
 Z_0/Z_\mu\ \ge\ a_0\,\exp\!\left(-\frac{\mathbb E_\nu[SH]}{p(1-t)a_0}\right).
\]
No pointwise division by the massless Pfaffian or exclusion of exact zeros (which have \(S=0\)). A lower bound on a genuine soft-sector fractional pressure plus a bounded weighted hard trace suffices; neither is established in the physical measure. Both constructions are precise criteria, not score claims.

BigInt replay: 10,184 exact assertions, 800 five-history synthetic mixtures, 90 strict optimum-positive cases with nonpositive standard cubic.

```js

const C=(n,k)=>{if(k>n)return 0n;let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n+1-j)/BigInt(j);return z;};
let tests=0, sharper=0, firstFail=0;
const check=x=>{if(!x)throw Error('check '+tests); tests++;};
for(let m=3;m<=15;m++)for(let a=2;a<m;a++)for(let n=0;n<=m;n++){
 const A=BigInt(a), N=BigInt(n), d=A*(A+1n);
 const p=(1n-N)*(N-A)*(N-A-1n);
 check(p<=BigInt(n===0)*d);
 check(p===d*(1n-N)+(4n*A-2n)*C(n,2)-6n*C(n,3));
}
for(let d=2;d<=11;d++)for(let s=0;s<80;s++){
 let m=7,tab=Array(m+1).fill(0n);
 for(let h=0;h<5;h++){
   let p=[1n];
   for(let i=0;i<m;i++){
    let x=BigInt(s%7===0?(h===0?0:i<(3+s%4)?d:0):(s*(i+7)+19*i*i+23*h*(i+1)+h*h)%(d+1));
    const t=Array(p.length+1).fill(0n);
    p.forEach((v,j)=>{t[j]+=v*(BigInt(d)-x);t[j+1]+=v*x;});p=t;
   }
   p.forEach((v,j)=>tab[j]+=BigInt(h+1+s%5)*v);
 }
 const moment=j=>tab.reduce((x,v,n)=>x+v*C(n,j),0n),
 [m0,m1,m2,m3]=[0,1,2,3].map(moment);
 let lo=0n,ld=1n, std;
 for(let a=2;a<m;a++){
   let A=BigInt(a),z=A*(A+1n),u=z*(m0-m1)+(4n*A-2n)*m2-6n*m3;
   check(u===tab.reduce((p,v,j)=>{const n=BigInt(j);return p+v*(1n-n)*(n-A)*(n-A-1n)},0n));
   check(u<=z*tab[0]);if(a===2)std=u;
   if(u*ld>lo*z){lo=u;ld=z;}
 }
 if(6n*lo>std*ld)sharper++;
 if(std<=0n&&lo>0n)firstFail++;
}
console.log({tests,sharper,firstFail});
```

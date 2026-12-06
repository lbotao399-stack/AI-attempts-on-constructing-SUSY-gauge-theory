// Exact positive curvature-loop, Jensen/ALT orientation and Feynman interval checks.
const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class F{
 constructor(n,d=1n){if(d<0n){n=-n;d=-d;}if(!d)throw Error('zero');const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 add(x){return new F(this.n*x.d+x.n*this.d,this.d*x.d)}
 sub(x){return new F(this.n*x.d-x.n*this.d,this.d*x.d)}
 mul(x){return new F(this.n*x.n,this.d*x.d)}
 div(x){return new F(this.n*x.d,this.d*x.n)}
 pw(k){return new F(this.n**BigInt(k),this.d**BigInt(k))}
}
const q=(n,d=1)=>new F(BigInt(n),BigInt(d)),z=q(0),o=q(1),tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mm=(...A)=>A.reduce((U,V)=>U.map(row=>tr(V).map(col=>col.reduce((s,x,j)=>s.add(x.mul(row[j])),z))));
const dg=(...x)=>x.map((v,i)=>x.map((_,j)=>i===j?v:z));
const pow=(A,k)=>{let B=dg(...A.map(()=>o));for(let i=0;i<k;i++)B=mm(B,A);return B};
const trace=A=>A.reduce((s,row,i)=>s.add(row[i]),z);
let ct=0;
function le(a,b){if(a.sub(b).n>0n)throw Error("false inequality");ct++}
function eq(a,b){if(a.sub(b).n)throw Error("not equal");ct++}
for(let a=1;a<=7;a++)for(let b=2;b<=9;b++)for(let c=0;c<=5;c++)for(let d=1;d<=4;d++)for(let e=2;e<=5;e++){
 const R=[[q(a+c*c),q(c)],[q(c),q(b+1)]],T=dg(q(d*d),q(e*e)),T2=dg(q(d),q(e)),K=dg(o.sub(q(1,d*d)),o.sub(q(1,e*e))),X=mm(T2,R,T2);
 for(let k=3;k<=5;k++){
  const lower=X[0][0].pw(k).add(X[1][1].pw(k)),upper=trace(mm(pow(R,k),pow(T,k)));
  const actual=trace(pow(X,k));le(lower,actual);le(actual,upper);le(trace(pow(R,k)),actual);
  // Return trace is really the excess and every fixed finite chain is positive.
  const excess=upper.sub(trace(pow(R,k)));le(z,excess);
  let zsum=z,coef=o;for(let n=1;n<=5;n++){
   coef=coef.mul(q(k+n-1,n));const term=trace(mm(pow(R,k),pow(K,n)));
   le(z,term);le(term,trace(pow(R,k)));zsum=zsum.add(coef.mul(term));
  }le(zsum,excess);
 }
 const U=[[q(a),q(c,10)],[q(c,10),q(b)]];
 // Same-field noncommuting cyclic curvature chain, with formal square roots removed.
 for(let r=3;r<=4;r++)for(let n=1;n<=5;n++){
   eq(trace(mm(pow(R,r),pow(mm(R,U),n))),trace(mm(pow(mm(U,R),n-1),U,pow(R,r+1))));
 }
}
for(let x=1;x<=16;x++)for(let s=1;s<=17;s++)for(let j=1;j<=11;j++)for(let p=1;p<=5;p++){
 const xx=q(x,11),ss=q(s,13),u=q(j,11),B=xx.add(u.mul(ss)),G=u.div(B);
 // Derivative of G^p, evaluated through the quotient and its exact simplification.
 const lhs=q(p).mul(G.pw(p-1)).mul(B.sub(u.mul(ss))).div(B.pw(2));
 eq(lhs,q(p).mul(xx).mul(u.pw(p-1)).div(B.pw(p+1)));
 const bound=o.div(xx.mul(xx.add(ss).pw(p))),endpoint=o.div(xx.add(ss)).pw(p).div(xx);
 eq(bound,endpoint);
}
console.log(ct+" exact curvature-chain, trace majorant/obstruction, and Feynman interval fixtures");

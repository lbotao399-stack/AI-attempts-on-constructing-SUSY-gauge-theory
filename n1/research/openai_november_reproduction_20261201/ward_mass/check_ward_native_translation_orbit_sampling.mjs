import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c);
const z=q(0),rng=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce(add,z);
const choices=(S,n)=>n?S.flatMap((x,i)=>choices(S.slice(i+1),n-1).map(a=>[x,...a])):[[]];
let chk=0;const eq=(a,b)=>{assert.deepStrictEqual(a,b);chk++;};
for(let a=-4;a<=4;a++)for(let b=-3;b<=3;b++){
 const N=7, D=3;
 const F=rng(N).map(g=>[q(a+1),q((g-2)**3+a*g-b,13),q(g*b-a,17)]);
 const A=rng(N).map(g=>[q(a+1),q(g*(a+1)-b,19),q(a*g,23)]);
 const R=rng(N).map(g=>rng(D).map(j=>sub(F[g][j],A[g][j])));
 const mu=rng(D).map(j=>div(sum(F.map(x=>x[j])),q(N))), A0=rng(D).map(j=>div(sum(A.map(x=>x[j])),q(N)));
 const p=1+((a+b)%5+5)%5;
 const S=[rng(p),rng(N).slice(p)];if(a<0)for(const s of S)for(let i=0;i<s.length;i++)s[i]=N-1-s[i];
 for(let n0=1;n0<=S[0].length;n0++)for(let n1=1;n1<=S[1].length;n1++){
  const nn=[n0,n1],cases=choices(S[0],n0).flatMap(x=> choices(S[1],n1).map(y=>[x,y]));
  const Y=cases.map(J=>rng(D).map(j=>add(A0[j],sum(J.map((s,h)=>mul(q(S[h].length,N*nn[h]),sum(s.map(g=>R[g][j]))))))));
  for(const i of rng(D)){
   eq(div(sum(Y.map(x=>x[i])),q(Y.length)),mu[i]);
   for(const j of rng(D)){
    const actual=div(sum(Y.map(x=>mul(sub(x[i],mu[i]),sub(x[j],mu[j])))),q(Y.length));
    const expected=sum(S.map((s,h)=>{
      const l=s.length;if(l===1)return z;
      const av=t=>div(sum(s.map(g=>R[g][t])),q(l));
      const C=div(sum(s.map(g=>mul(sub(R[g][i],av(i)),sub(R[g][j],av(j))))),q(l-1));
      return mul(mul(q(l*l,N*N),sub(q(1,nn[h]),q(1,l))),C);
    }));
    eq(actual,expected);
   }
  }
 }
}
console.log(chk+' exact translation-orbit checks');

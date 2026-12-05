import assert from 'node:assert/strict';
let checks=0;
const eq=(a,b)=>{assert.equal(a,b);checks++},ok=x=>{assert.ok(x);checks++};
const abs=x=>x<0n?-x:x, sum=x=>x.reduce((a,b)=>a+b,0n);
const dot=(a,b)=>sum(a.map((v,i)=>v*b[i]));
const mul=(B,x)=>B.map(a=>dot(a,x));
const Q=(B,x,y=x)=>dot(x,mul(B,y));
const sub=(a,b)=>a.map((v,i)=>v-b[i]);
const I=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>i===j?1n:0n));
const B=I.map(a=>a.map(()=>0n)); B[0][3]=B[3][0]=-1n;B[1][2]=B[2][1]=1n;
let ps=0;
for(let t=1n;t<=384n;t++){
 const X=Array.from({length:5},(_,i)=>Array.from({length:7},(_,j)=>((BigInt(i+3)*(t+BigInt(j+3))+(BigInt(i*j)))%19n)-9n));
 const probs=[1n+(t%4n),9n,7n+(t%6n),11n,3n], Z=sum(probs);
 const v=I.map((a,j)=>sum(X.map((x,i)=>probs[i]*x[j])));
 const c=I.map((a,j)=>BigInt(j+1)-(t%6n));
 const l=mul(B,c);
 for(const dir of [...I,l]){
  const xs=X.map(x=>dot(dir,x)), mu=dot(dir,v);
  const left=sum(xs.flatMap((x,i)=>xs.map((y,j)=>probs[i]*probs[j]*(x-y)**2n)));
  const right=2n*(Z*sum(xs.map((x,i)=>probs[i]*x*x))-mu*mu);
  eq(left,right);
  ok(left>=0n);
 }
 const Xbar=X[Number(t%5n)].map(a=>a*Z), ctr=c.map(a=>a*Z), d=sub(Xbar,ctr),e=sub(v,Xbar);
 eq(Q(B,v)-Q(B,Xbar),2n*dot(mul(B,ctr),e)+2n*Q(B,d,e)+Q(B,e));
 const radi=e.map((x,i)=>abs(x)+(BigInt(i)+t)%4n);
 const lin=abs(dot(mul(B,ctr),e))+t%4n;
 const rad=2n*lin+2n*dot(mul(B,d).map(abs),radi)+sum(B.map((row,i)=>radi[i]*dot(row.map(abs),radi)));
 ok(abs(Q(B,v)-Q(B,Xbar))<=rad);
 const xx=X.flat().map(abs);ok(xx.every(q=>q<=9n));ps++;
}
const c=[2n,2n,2n,2n,0n,0n,0n],lc=mul(B,c);
const F=[[1n,1n,-1n,-1n,0n,0n,0n],[-1n,-1n,1n,1n,0n,0n,0n]];
eq(dot(lc,F[0]),0n);eq(dot(lc,F[1]),0n);ok(F[0][0]!==F[1][0]);
console.log({checks,fixtures:ps});
